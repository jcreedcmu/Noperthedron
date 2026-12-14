//! Find a common separating direction by intersecting half-planes.
//!
//! The two groups of variables are disjoint. Transforming the outer and inner
//! matrices separately costs 9 and 27 controls, respectively. We never form
//! the 243 coefficients of each gap, or sample angles. This is a heuristic
//! search only. Lean checks the resulting witnesses with integer arithmetic.
use super::{
    blend_pt, box_polys, domain_excluded, geom::*, poly::P, proj_pts, scaled_widths, Blend,
    BoxPolys, Bx, Ctx,
};

type V2 = [f64; 2];

fn dot(a: V3, b: V3) -> f64 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
}

/// Quadratic Bernstein control values on the normalized box, axis 0 fastest.
fn controls<const N: usize>(p: &P) -> [f64; N] {
    let mut data: [f64; N] = p.c.as_slice().try_into().unwrap();
    let mut s = 1;
    while s < N {
        for chunk in data.chunks_exact_mut(3 * s) {
            for i in 0..s {
                let (a, b, c) = (chunk[i], chunk[i + s], chunk[i + 2 * s]);
                chunk[i] = a - b + c;
                chunk[i + s] = a - c;
                chunk[i + 2 * s] = a + b + c;
            }
        }
        s *= 3;
    }
    data
}

/// Find a violated inequality, if any. Return its gap
/// and slope as functions of the free direction component.
fn constraint(verts: &[V3], q: &[V3; 27], pair: Option<usize>, w: V3, b: V3) -> (f64, f64) {
    // If ρ starts at zero, the first nine controls equal the paired vertex.
    // That vertex must beat every other T, and the remaining controls must
    // beat it. Against the pair, the middle and far ρ controls are positive
    // multiples of the endpoint values of the linear, divided gap.
    let mut best = f64::NEG_INFINITY;
    let mut outer = 0;
    for (j, &p) in verts.iter().enumerate() {
        let h = dot(w, p);
        if h > best && Some(j) != pair {
            best = h;
            outer = j;
        }
    }
    let mut start = 0;
    if let Some(j) = pair {
        let h = dot(w, verts[j]);
        if h - best <= EPS {
            return (h - best, dot(b, verts[j]) - dot(b, verts[outer]));
        }
        outer = j;
        best = h;
        start = 9;
    }
    let mut worst = f64::INFINITY;
    let mut inner = 0;
    for j in start..27 {
        let h = dot(w, q[j]);
        if h < worst {
            worst = h;
            inner = j;
        }
    }
    (worst - best, dot(b, q[inner]) - dot(b, verts[outer]))
}

const EPS: f64 = 1e-10;

struct Net {
    outer: [[V3; 2]; 9],
    inner: [M3; 27],
}

impl Net {
    fn new(bp: &BoxPolys) -> Option<Self> {
        // Division preserves signs when every denominator control is
        // positive. Subdivide coarse boxes with small or negative controls.
        let den = controls::<27>(&bp.dr);
        if den.iter().any(|&d| d < 0.1) {
            return None;
        }
        let o = [0, 1].map(|i| [0, 1, 2].map(|j| controls::<9>(&bp.no[i][j])));
        let q = [0, 1, 2].map(|i| [0, 1, 2].map(|j| controls::<27>(&bp.cnr[i][j])));
        Some(Self {
            outer: std::array::from_fn(|k| o.map(|row| row.map(|x| x[k]))),
            inner: std::array::from_fn(|k| q.map(|row| row.map(|x| x[k] / den[k]))),
        })
    }

    /// For outer control i, require min_j α_i(w)·Q_j S > max_T α_i(w)·T.
    /// Each (j,T) gives a linear constraint on w. Only generate constraints
    /// violated at an endpoint. Once both endpoints pass, so does the interval.
    fn direction(&self, verts: &[V3], s: V3, normal: V2, pair: Option<usize>) -> Option<[i32; 2]> {
        // Fix the dominant component of the centre normal to ±1.
        // The other component t varies over a neighbourhood of that normal.
        let axis = usize::from(normal[1].abs() > normal[0].abs());
        let sign = normal[axis].signum();
        let mut lo = -2.0;
        let mut hi = 2.0;
        let q = self.inner.map(|m| mv(&m, &s));
        // Try opposite corners before the remaining controls.
        for i in [0, 8, 2, 6, 1, 7, 3, 5, 4] {
            let a = self.outer[i][axis].map(|x| sign * x);
            let b = self.outer[i][1 - axis];
            for left in [true, false] {
                loop {
                    let t = if left { lo } else { hi };
                    let w = [a[0] + t * b[0], a[1] + t * b[1], a[2] + t * b[2]];
                    let (gap, slope) = constraint(verts, &q, pair, w, b);
                    if gap > EPS {
                        break;
                    }
                    if (left && slope <= 0.0) || (!left && slope >= 0.0) {
                        return None;
                    }
                    // Move just inside the feasible half-line.
                    let cut = t + (2. * EPS - gap) / slope;
                    if !cut.is_finite() || cut == t {
                        return None;
                    }
                    if left {
                        lo = cut;
                    } else {
                        hi = cut;
                    }
                    if lo >= hi {
                        return None;
                    }
                }
            }
        }
        // Smallest denominator with a lattice direction strictly inside.
        for d in 1..=1024 {
            let n = (lo * d as f64).floor() as i32 + 1;
            if n.abs() <= 1024 && (n as f64) < hi * d as f64 {
                let mut w = [n; 2];
                w[axis] = d * sign as i32;
                return Some(w);
            }
        }
        None
    }
}

/// Only a point outside the outer shadow at the box centre can separate.
/// Score by the greatest violation of a supporting edge there.
pub(super) fn witness(ctx: &Ctx, b: &Bx, bp: &BoxPolys) -> Option<String> {
    let net = Net::new(bp)?;
    let o = outer(b.c(0), b.c(1));
    let r = b.r_at([0.0; 3]);
    let q = proj_pts(
        &mm(&o, &mm(&chart(b.chart), &cay(r[0], r[1], r[2]))),
        &ctx.verts,
    );
    let p = proj_pts(&o, &ctx.verts);
    let h = hull(&p);
    let edges: Vec<_> = h
        .iter()
        .zip(h.iter().cycle().skip(1))
        .map(|(&i, &j)| {
            let x = p[j][1] - p[i][1];
            let y = p[i][0] - p[j][0];
            let l = (x * x + y * y).sqrt();
            ([x / l, y / l], (x * p[i][0] + y * p[i][1]) / l)
        })
        .collect();
    let score = |s: V2| {
        let mut best = (0., [0.; 2]);
        for &(w, t) in &edges {
            let gap = w[0] * s[0] + w[1] * s[1] - t;
            if gap > best.0 {
                best = (gap, w);
            }
        }
        best
    };
    let touching = b.blowup() && b.lo[4] == 0.;
    let mut pool = vec![];
    for (i, &s) in q.iter().enumerate() {
        // Antipodes give the same test with -w.
        if s[0] < 0. {
            continue;
        }
        let pair = if touching { ctx.pair(b.chart, i) } else { None };
        let (gap, w) = score(s);
        if gap > 0. {
            pool.push((gap, i, w, pair));
        }
    }
    pool.sort_unstable_by(|x, y| y.0.total_cmp(&x.0));
    for &(_, i, w, pair) in &pool {
        if let Some([x, y]) = net.direction(&ctx.verts, ctx.verts[i], w, pair) {
            return Some(format!("G{i}:{x}:{y} "));
        }
    }
    // Try nearby projected vertices in eighths, up to the midpoint.
    // On chart 0 at ρ=0 a blend cannot strictly beat both of its endpoints.
    if !touching || b.chart == 4 {
        for &(_, i, _, _) in pool.iter().take(6) {
            for (j, &s) in q.iter().enumerate() {
                if j == i {
                    continue;
                }
                let dx = q[i][0] - s[0];
                let dy = q[i][1] - s[1];
                if dx * dx + dy * dy > 0.4 {
                    continue;
                }
                for k in 1..=4 {
                    let t = k as f64 / 8.;
                    let (gap, w) = score([q[i][0] - dx * t, q[i][1] - dy * t]);
                    if gap <= 0. {
                        break;
                    }
                    let v = blend_pt(ctx, &Blend { a: i, c: j, k, w });
                    if let Some([x, y]) = net.direction(&ctx.verts, v, w, None) {
                        return Some(format!("B{i}:{j}:{k}:{x}:{y} "));
                    }
                }
            }
        }
    }
    None
}

/// Prefer the split certifying more children outright. Break ties by
/// geometric width, giving extra weight to the radial coordinate.
pub(super) fn split_axis(ctx: &Ctx, b: &Bx) -> usize {
    let mut widths = scaled_widths(b);
    if b.blowup() {
        // The divided gap still depends on the face coordinates at ρ=0.
        // Do not let their widths vanish as the radial interval shrinks.
        for i in 2..4 {
            widths[i] = widths[i].max(0.5 * b.h(i));
        }
    }
    widths[4] *= 1.5;
    let mut order = [0, 1, 2, 3, 4];
    order.sort_by(|&a, &b| widths[b].total_cmp(&widths[a]));
    let passes = |x: &Bx| {
        let p = box_polys(x);
        domain_excluded(ctx, x, &p).is_some() || witness(ctx, x, &p).is_some()
    };
    let mut best = (0, order[0]);
    for d in order {
        let (l, r) = b.split(d);
        let n = passes(&l) as u32 + passes(&r) as u32;
        if n > best.0 {
            best = (n, d);
        }
        if n == 2 {
            break;
        }
    }
    best.1
}

#[cfg(test)]
mod tests {
    use super::*;

    const X: V3 = [1., 0., 0.];
    const Y: V3 = [0., 1., 0.];
    const ID: M3 = [X, Y, [0., 0., 1.]];

    #[test]
    fn narrow_interval() {
        // Comparing X with the two vertices requires 0.331 < t < 0.334.
        let net = Net {
            outer: [[X, Y]; 9],
            inner: [ID; 27],
        };
        let verts = [[1.331, -1., 0.], [0.666, 1., 0.]];
        assert_eq!(net.direction(&verts, X, [1., 0.], None), Some([3, 1]));
        let blocked = [verts[0], [0.67, 1., 0.]];
        assert_eq!(net.direction(&blocked, X, [1., 0.], None), None);
    }

    #[test]
    fn contact_only_at_zero_radius() {
        let mut net = Net {
            outer: [[X, Y]; 9],
            inner: [ID; 27],
        };
        let verts = [X, [0., 0., 0.]];
        for m in &mut net.inner[9..] {
            m[0][0] = 1.01;
        }
        // Equality at the first nine controls only passes with an exact pair.
        assert!(net.direction(&verts, X, [1., 0.], None).is_none());
        assert!(net.direction(&verts, X, [1., 0.], Some(0)).is_some());
        net.inner[10] = ID;
        assert!(net.direction(&verts, X, [1., 0.], Some(0)).is_none());
    }
}
