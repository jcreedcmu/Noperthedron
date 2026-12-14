# A rational-coordinate (Cayley) proof that the Noperthedron is not Rupert

This is the design of the proof of `¬ IsRupert exactVerts`. Every pose coordinate is
rational and every leaf check is exact polynomial arithmetic. This file describes the
parametrization and the reduction, with every step.

## Notation

* `P` is the hull of the 90 vertices `exactVerts = {±Rz(2πk/15) C_i}`.
* `G = {g_k = Rz(2πk/15) : k = 0..14}` (proper symmetries); also `P = −P`.
* `proj(x) = (x₀, x₁)`. A pose is a pair `(R_o, R_i)` of rotations. The *view* of `R` is
  `n(R) = Rᵀ e_z` (its third row).
* `Cay(r)` is the Cayley rotation with numerator `N(r)` (`cayleyNumeratorMatrix` in
  NopertTriakisTetrahedron) and denominator `D(r) = 1 + |r|²`. It rotates about `r` by
  `2·atan|r|`. `tr Cay(r) = (3 − |r|²)/(1 + |r|²)`.
* `s(u, v) = Cay(v, −u, 0)`. Its view is the inverse stereographic image
  `n = (2u, 2v, 1 − u² − v²)/(1 + u² + v²)`. Polar angle `φ` and azimuth `θ` satisfy
  `u + iv = tan(φ/2)·e^{iθ}`.
* `H_n = 2nnᵀ − I` (half-turn about `n`). `H_n = sᵀ Rz(π) s` for `s = s(u,v)`.
* `τ = −Refl_{θ₃}`, where `θ₃` is the azimuth of `C3` and `Refl_{θ₃}` is the reflection in
  the vertical plane through `C3`. Its entries are rational: `cos 2θ₃ = (x²−y²)/(x²+y²)` and
  `sin 2θ₃ = 2xy/(x²+y²)` with `(x, y) = (C3₀, C3₁)`. `τ` is a half-turn about a horizontal
  axis. It maps the 30 copies of `C3` onto themselves, but it does **not** map `P` to itself.
* Chart bases `B₀ = I`, `B₁ = diag(1,−1,−1)`, `B₂ = diag(−1,1,−1)`, `B₃ = diag(−1,−1,1)`
  (the Klein four-group of NopertTriakisTetrahedron's atlas), and `B₄ = τ`.

## Moves that preserve the Rupert property

Write `Sh(R) = proj(R P)`.

1. **Offset.** Because `P = −P` and `P` is convex, a Rupert passage with an offset gives one
   with offset 0. This is `Cayley.exists_rupPair` (via `common_center`). From now on, a Rupert pose
   means `Sh(R_i) ⊆ interior Sh(R_o)` (the inner shadow is compact, so no closure is needed).
2. **Common left factor.** Take `L ∈ SO(3)` with `L e_z = ±e_z`, i.e. `Rz(δ)` or `Rx(π)Rz(δ)`.
   Then `proj ∘ L = ℓ ∘ proj` for a linear isometry `ℓ` of the plane. So `(L R_o, L R_i)` is
   Rupert iff `(R_o, R_i)` is. Since `Rx(π)` maps the view `n` to `−n`, this move can flip
   the outer view.
3. **Symmetries.** `(R_o g, R_i)` and `(R_o, R_i g)` for `g ∈ G`, since `gP = P`.
4. **Inner half-turn.** `(R_o, Rz(π) R_i)`, since `Sh(Rz(π)R) = −Sh(R) = Sh(R)` because
   `P = −P`.

## Reduction

Take a Rupert pose (offset 0).

**Step A: outer view.** Let `n = n(R_o)`. Use move 2 with `Rx(π)` to get `n_z ≥ 0`. Use move 3
on the outer rotation to put the azimuth in `[0, 2π/15]`. To see this directly, let `(x_k,y_k)`
be the horizontal components of the view of `R_o g_k`. Maximize `x_k + x_{k+1}` over the 15
adjacent pairs. Comparing with the preceding and following pairs gives `x_{k+1} ≥ x_{k−1}`
and `x_k ≥ x_{k+2}`. Since `x_{k+1} − x_{k−1} = 2 sin(2π/15) y_k`, we have `y_k ≥ 0 ≥ y_{k+1}`.
These are the two wedge inequalities, and they hold at the pole too.
Then the new view is `n(s(u,v))` for unique
`(u, v)` with

    u ≥ 0,  0 ≤ v ≤ m·u,  u² + v² ≤ 1      (m ≥ tan(2π/15) rational; using a larger m is sound)

(at the pole, `u = v = 0`). Now `L := R_o s(u,v)ᵀ` fixes `e_z`, so `L = Rz(δ)`. Move 2 with
`Lᵀ` makes `R_o = s(u,v)`.

**Step B: relative rotation.** Let `Q = R_oᵀ R_i`. Moves 3 (inner) and 4 act on `Q` by
`Q ↦ Q g` and `Q ↦ H_n Q`, and leave `n` fixed. The orbit is `O(Q) = {H_n^ε Q g}`, with 30
elements. Pick `Q* ∈ O(Q)` maximizing

    F(X) = max(tr X, tr(τᵀX) − δ)        (δ = 1/8)

The point of `F`: every exactly aligned configuration has a representative at `Q* = I` or
`Q* = τ`. The bias `δ` breaks ties in favour of `I` where the two aligned sheets cross. That
happens at isolated horizontal views, where `H_n g = τ`.

**Step C: chart.** Pick `j ∈ argmax_k tr(B_kᵀ Q*)`. If `j ≤ 3`, NopertTriakisTetrahedron's
`cayley_mem_unit_cube_of_maximal_chart` gives `Q* = B_j Cay(r)` with `r ∈ [−1,1]³`. If
`j = 4`, then `tr(τᵀQ*) ≥ max_k≤3 tr(B_kᵀQ*) ≥ 0`, because the four Klein traces sum to 0
(`exists_chart_trace_nonneg`). So `exists_cayleyMatrix_of_trace_nonneg` gives
`τᵀQ* = Cay(r)` with `|r|² ≤ 3`, hence `|r|∞ ≤ 2`.

**Result.** Some reduced pose `(u, v, j, r)` is Rupert, with `R_o = s(u,v)` and
`R_i = s(u,v) B_j Cay(r)`. It satisfies the wedge and disk inequalities, chart maximality
`tr(B_kᵀQ) ≤ tr(B_jᵀQ)`, and orbit maximality `F(X) ≤ F(Q)` for all `X ∈ O(Q)`. Boundedness:
`(u, v) ∈ [0,1] × [0,1/2]`, `r ∈ [−1,1]³` (charts 0–3) or `[−2,2]³` (chart 4).

Charts 0 and 4 are *blown up*: `r = ρc` with `c` on a face of `∂[−1,1]³` (6 faces) and
`ρ = |r|∞ ∈ [0, 1]` (chart 0) or `[0, 2]` (chart 4). Every root box has dyadic endpoints.

## Polynomial form

All checks multiply through by the positive denominators `D_o = 1 + u² + v²` and `D_r`.
For an inner point `S ∈ P`, an outer vertex `T` and a direction `w ∈ ℚ²`:

    gap(S,T,w)·D_o·D_r = α(u,v) · (B_j N(r) S − D_r(r) T),
    α = w₀·N_o[0,:] + w₁·N_o[1,:]

This is a bilinear form: degree ≤ 2 in each of `u, v`, times degree ≤ 2 in each of the three
`r` (or `c, ρ`) variables. In the normalized box coordinates `t ∈ [-1,1]⁵` it is bounded below
either by its coefficients (constant term minus the absolute values of the terms with an odd
exponent and the negative terms with all-even exponents) or by its least Bernstein coefficient.

## Certificates

A gap certificate gives a point `S ∈ P` and a nonzero direction `w` such that the projection
of `R_i S` scores at least as high as every projected outer vertex. By convexity the same
bound holds on the whole outer shadow, and it is strict on the interior. This rules out
a Rupert passage even at exact contact. Both vertices and blends give points of `P` directly.

* **Domain:** one reduction inequality is strictly violated on the whole box.
* **Global:** `(S, w)`: the lower bound of `gap(S,T,w)·D_oD_r` is `≥ 0` for all 90 `T`.
* **Blown-up (charts 0, 4):** `(S, w)` with paired vertex `σ(S) = B_j S` (`σ = id` for
  chart 0; for chart 4, `S` must be one of the 30 `C3` copies). Then exactly
  `gap(S, σS) D_oD_r = 2ρ · α · B_j (c×S + ρ c×(c×S))`. The checker bounds the bracket
  `L ≥ 0`, together with the plain gaps for `T ≠ σS`. This is the blow-up/zoom step. Nothing
  else is needed because the aligned set is exactly `ρ = 0`.

## Irrational data

The checker computes all 90 vertices from three seed points and the sine and cosine
tables. Their products have denominator `2^160` and coordinate error at most `2⁻⁶¹`.
Rounding to the nearest multiple of `2⁻⁷⁷` keeps the error below `ε = 2⁻⁶⁰`.
Storing the result over `2^80` leaves three zero bits in each numerator. Consequently
every blend `((8 − k) S_a + k S_c)/8` is exact on the stored grid. Its coordinate error
is a convex combination of the two endpoint errors, so the same `ε` suffices.

An orthogonal matrix takes a coordinate error of `ε` to at most `2ε` per coordinate.
After clearing denominators the two points together cost at most `4 D_o D_r ε‖w‖₁`,
with `D_o ≤ 2` and `D_r ≤ 13`. At paired contact the linear map
`S ↦ c×S + ρ c×(c×S)` takes coordinate errors to at most `10ε`. Thus the same margin
`128ε‖w‖₁` covers both the ordinary gap and the divided gap `2L`, before multiplying by
the integer chart scale. The domain tests allow `9ε` in the trace for the error in `g_k`.

## Why chart 4 and the bias

* The z-axis view of the Noperthedron is an exact regular 30-gon: only the `C3` copies lie
  on the hull. Near the pole, the hull consists of `C3` copies only. Their orbit has the extra
  half-turn symmetry `τ`, so the poses `(n, τ)` with `n` near the pole are exactly aligned
  (zero margin) without being symmetric poses of `P`. Hence chart 4. [SY25] handles these
  with its local theorem.
* Where the `τ` sheet meets the `I` sheet (two horizontal views per wedge, `H_n g = τ`), the
  plain max-trace reduction ties. The bias `δ` fixes this.

## The certificate

The floating-point search in [CayleySearch.lean](../CayleySearch.lean) solves
for a separating direction on the whole box. The search is untrusted. The kernel still checks
each proposed witness using the original integer polynomial tests.

### Finding directions

Fix an inner point `S`. The two groups of variables in the gap polynomial are disjoint.
Write `A_i` for the 9 quadratic Bernstein controls of the first two rows of the outer
numerator and `B_j, d_j` for the 27 controls of the relative rotation numerator (including
the chart base) and denominator. The gap against outer vertex `T` has controls

    wᵀ A_i (B_j S − d_j T).

When all `d_j` are positive, set `q_j = B_j S / d_j`. For each `i`, all comparisons reduce to

    min_j wᵀ A_i q_j > max_T wᵀ A_i T.

This takes two scans of lengths 27 and 90. The minimizing and maximizing indices give a
linear inequality in `w`. Fix one component of `w` to ±1 using a separating edge normal at
the centre of the box, and let the other range over `[-2,2]`. If an endpoint fails, the
violated inequality cuts off an interval. Once both endpoints pass, linearity proves every
intermediate direction works for this control. After all nine controls, choose a rational
in the surviving interval with small denominator and clear denominators. The checker accepts
components up to 1024. The search can miss a witness and subdivide further.

At a paired contact with `ρ ∈ [0,h]`, the first nine inner controls equal the paired vertex.
We require it to beat every other outer vertex, and the remaining controls to beat it.
Indeed, for any fixed controls of the other variables, the paired gap is `ρ L(ρ)` with
`L` linear. Its three radial Bernstein controls are `0, h L(0)/2, h L(h)`. The last two
therefore test exactly the endpoint signs of the divided gap.

### Choosing points and splitting

At the centre of the box the search ranks projected inner vertices by how far they lie
beyond a supporting edge of the outer hull. Antipodes give equivalent tests with opposite
directions. If no vertex works, the search tries points `((8 − k) v_a + k v_c)/8` between
a promising vertex and a nearby projected vertex. A blend can work when the best vertex
changes across the box. On chart 0 at `ρ = 0` it cannot strictly beat both endpoints.

The search first splits each root four levels deep for parallelism. After that it prefers
the split that certifies the most children immediately, breaking ties by scaled width.
Face coordinates retain weight as `ρ` tends to zero because the divided gap depends on them.
An orbit comparison that loses at the centre or a corner cannot exclude the box.
For candidates that survive this filter we run the exact domain test. The search reuses
successful leaf witnesses from the chosen split.

### Checking in bounded pieces

[CayleyKernel/Prove.lean](../CayleyKernel/Prove.lean) hands each of 16 workers one
piece of each root. Cyclic shifts distribute the difficult pieces across workers.
Each worker searches one piece at a time, with a limit of 8,192 leaves and 50 more
levels of subdivision. Exceeding either bound fails the build.

In a reference run the largest piece had 4,949 leaves. The 15 trees together had
176,779 leaves (123,400 gap, 24,167 blended, 29,212 domain). Floating-point choices
can change the trees. Only acceptance by the exact checker matters for the proof.

The worker submits a private theorem for each maximal subtree of at most 16 leaves. Its proof
uses `certified_chunk b t (Eq.refl true)`, so the kernel has to reduce `checkTree b t`
to `true`. Each declaration gets a fresh reduction cache. The theorem states just
`Certified b`, meaning that *some* accepted tree exists for the box.

Given certificates for the two halves, `certified_split` constructs one for the parent.
It joins the two existential witnesses at a split node. The kernel only needs to compare
the child boxes with the result of that split. The same lemma joins the 16 pieces of
each root. The coverage proof can therefore reason about ordinary trees throughout.

### Text format

[`cayleyCert export`](../CayleyCert.lean) writes 15 trees in `rootBox` order,
separated by whitespace. The first three roots are charts 1–3, followed by
faces 0–5 of chart 0 and then faces 0–5 of chart 4. Each tree is a preorder
sequence of whitespace-separated tokens.

| Token | Meaning |
| --- | --- |
| `S<d>` | Bisect coordinate `d` (0–4), then read the lower and upper subtrees in that order. |
| `D<code>` | Exclude the box by the indicated domain inequality. |
| `G<s>:<x>:<y>` | Use inner vertex `s` and integer direction `(x,y)`. |
| `B<a>:<c>:<k>:<x>:<y>` | Use the blend `((8-k) v_a + k v_c)/8` and direction `(x,y)`. |

Vertex indices follow [the checker's table](Checker/Data.lean). The root and
the path of splits determine each box, so no coordinates appear in the file.
