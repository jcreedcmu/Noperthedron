# A projective proof of the Noperthedron theorem

Run `lake build` to search and kernel-check all 12 roots and prove
[Cayley.Kernel.exists_not_rupert](../CayleyKernel/Main.lean).
Run `lake build Cayley` to check the general arguments alone.

## Keep the line of sight

Write the rotations as $R$ and $RQ$. The last row of $R$ gives the viewing
direction. The first two rows merely choose axes on the screen.
[The symmetry reduction](Soundness/Reduction/Reduced.lean) puts
the viewing direction in the wedge $x,z\ge0$, $0\le y\le 57x/128$.
Every such unit vector has $x+z>0$. Intersect its ray with $x+z=1$ to get

$$n=(u,\tfrac{57}{128}uv,1-u),\qquad 0\le u,v\le1.$$

At the pole $u=0$ any $v$ works. [Projective.lean](Soundness/Reduction/Projective.lean) keeps $R$
throughout the reduction, avoiding the construction of a canonical outer
rotation.

## Reduce the relative rotation

Let $P$ be the convex hull of the 90 vertices $\pm g_k C_i$, where
$g_k=R_z(2\pi k/15)$. Central symmetry eliminates translations and lets
us turn the inner shadow by $\pi$. The inner symmetries and this half-turn
let us replace $Q$ by any $H(n)^e Q g_k$, where $e\in\{0,1\}$ and $H(n)$
is the half-turn about the viewing ray.

The two chart bases are $B_0=I$ and $B_1=\tau$, where $\tau$ is minus the
reflection in the vertical plane through $C_3$. It permutes the 30 copies
of $C_3$. If $x,y$ are the first two coordinates of $C_3$, the quaternions
$A_0=(1,0,0,0)$ and $A_1=(0,-y,x,0)$ represent these bases. Keep
$A_1$ unnormalized, so $\kappa=x^2+y^2$ slightly favors the identity.

Choose the orbit representative and chart together by maximizing

$$\|A_j\|^2(1+\operatorname{tr}(B_j^\mathsf{T}Q))
  =4\langle A_j,q\rangle^2/\|q\|^2,$$

where $q$ represents $Q$. [Quaternion.lean](Soundness/Reduction/Quaternion.lean)
proves this identity. The maximum is positive. One of the two bases makes
the last diagonal entry of $B_j^\mathsf{T}Q$ nonnegative, and an axial
symmetry makes the sum of the first two nonnegative. We can therefore
rescale $q$ to $A_j(1,r)$, giving $Q=B_j\operatorname{Cay}(r)$.

Right multiplication by $G_k=(\cos(k\theta),0,0,\sin(k\theta))$,
$\theta=2\pi/15$, rotates two orthogonal coordinate planes. These are
the scalar and $z$ plane and the $x,y$ plane. The corresponding rotations
$g_{2k}$ exhaust the axial symmetries. For each plane choose the phase
with maximum absolute first component $|p|$. The adjacent phases give
$|p\cos\theta\pm t\sin\theta|\le |p|$, hence $|t|\le 11|p|/50$.
Applying this bound in both planes gives $|r_z|\le11/50$ and

$$r_x^2+r_y^2\le (1+(11/50)^2)
\begin{cases}1/\kappa & j=0,\\ \kappa & j=1.\end{cases}$$

[Zone.lean](Soundness/Reduction/Zone.lean) proves that
$\rho=\max(|r_x|,|r_y|,2|r_z|)$ is at most $17/16$ or $1$, respectively.
Write $r=\rho c$ with $c=(d_x,d_y,d_z/2)$ for a cube face point $d$.
At zero radius any face works. Retaining the direction there makes the
contact test below polynomial.

## Certify the existence of a screen direction

For a point $S\in P$, find two vectors $a,b$
such that each $w\in\{a,b\}$ satisfies

$$w\cdot QS>0,\qquad w\cdot QS\ge w\cdot T\quad\text{for every vertex }T\text{ of }P.$$

Also require $n\cdot a>0>n\cdot b$. Then

$$w_* = -(n\cdot b)a + (n\cdot a)b$$

lies on the screen and satisfies both inequalities by positive linearity.
Its positive score ensures that it is nonzero. Thus $QS$ projects outside
the interior of the outer shadow.

The certificate fixes $S,a,b$ over a box. The actual screen direction $w_*$
may vary with the view. Only the two signs depend on the viewing coordinates.
[View.lean](Soundness/Leaf/View.lean) minimizes each sign over its rectangle using endpoint
values. [Scores.lean](Soundness/Leaf/Scores.lean) compares each normal with all 90 outer
vertices in one packed integer test. [Gap.lean](Soundness/Leaf/Gap.lean) proves the support
inequalities, including the special case where $QS$ meets its matching
vertex at zero radius. There the displacement and its error bound both
vanish, and the proof never divides by the radius.

## Support and contact

The checker computes all 90 vertices from three seed points and the sine and cosine
tables. Their products have denominator `2^160` and coordinate error at most `2⁻⁶¹`.
Rounding to the nearest multiple of `2⁻⁷⁷` keeps the error below `ε = 2⁻⁶⁰`.
Storing the result over `2^80` leaves three zero bits in each numerator. Consequently
every blend `((8 − k) S_a + k S_c)/8` is exact on the stored grid. Its coordinate error
is a convex combination of the two endpoint errors, so the same `ε` suffices.

For each normal the checker finds the maximum tabulated outer score by
verifying a proposed maximizing vertex. It compares that score to the
moving inner point using a single polynomial after clearing the positive
denominator $D=1+\|r\|^2$. The margin $128\varepsilon\|w\|_1$ covers
the coordinate errors after rotation and multiplication by $D\le 13$.

When the box touches $\rho=0$ and $B_j S$ is a known outer vertex,
the checker verifies that this vertex supports the outer hull for each
normal, allowing for rounding. For this vertex the comparison factors as

$$D(QS-B_jS)=2\rho B_j\big(c\times S+\rho c\times(c\times S)\big).$$

The coordinate error inside the bracket is at most $10\varepsilon$.
Applying $B_j$ increases this bound to $20\varepsilon$. Thus multiplying
the ordinary margin by $2\rho$ covers the error in this comparison,
including at zero radius.

## Bernstein coefficients on the lifted corners

After clearing $D$, both comparisons are quadratic in $p=(1,r,\rho)$.
Write the gap minus the margin as $p^T M p$ with $M$ symmetric.
Each component of $p$ is affine separately in the two face coordinates
and in $\rho$. Interpolating in each variable gives $p=\sum_i\lambda_i p_i$,
where $p_i$ are the eight corner lifts and the weights are nonnegative.
Consequently

$$p^T M p=\sum_{i,j}\lambda_i\lambda_j p_i^T M p_j.$$

Each corner weight is a product of three endpoint weights. In
$\lambda_i\lambda_j$ each variable contributes a lower endpoint twice,
one endpoint of each kind, or an upper endpoint twice. Thus there are only
$3^3=27$ products to consider. Group the terms with equal weights and
check that each sum is nonnegative. These sums are the Bernstein
coefficients up to positive factors. Checking only the eight diagonal
terms would miss the mixed coefficients.

The two normals use the same rotated point. To share that calculation,
[Leaf.lean](Checker/Leaf.lean) polarizes the vector $DQS$ before
taking either dot product. For $p=(\alpha,u,\rho)$ and $p'=(\beta,v,\rho')$
the polarized denominator is $d=\alpha \beta+u\cdot v$. The polarized numerator
before applying $B_j$ is

$$ (\alpha \beta -u\cdot v)S+u(v\cdot S)+v(u\cdot S)+(\alpha v+\beta u)\times S. $$

At contact subtract $dS$ before applying $B_j$ and scale the margin by
$\alpha \rho'+\beta \rho$. Thus each normal needs just a dot product and the
corresponding score and margin terms.

Following the [fixed-degree packing idea in NopertsRoundup](https://github.com/dwrensha/NopertsRoundup/commit/8c3c45d5b3e2923d6283efcbf52486690cd6d850),
[Polar.lean](Soundness/Leaf/Polar.lean) uses integer interpolation weights
to compute all 27 sums at once. Let $e(i)$ read the three
bits of $i$ as ternary digits. With $T=2^{288}$, evaluate the quadratic
form at $\sum_i T^{e(i)}p_i$ after clearing the common corner denominators.
Entry $(i,j)$ contributes to slot $e(i)+e(j)$. No digit sum exceeds two,
so the slot records the number of upper endpoints in each variable.

The checker bounds the box exponent by 16, each point coordinate by
$2^{88}$ in magnitude, the normal's one-norm by $2^{46}$ and the absolute
outer score by $2^{127}$. The proof evaluates the formula at these bounds
once for each chart and contact case, replacing subtraction with addition.
Each term has magnitude at most $2^{280}$, so even the sum of 64 such
terms has magnitude below $T/2$. Adding $T/2$ in every slot lets the
checker read all the sign bits at once.
[Bounds.lean](Soundness/Leaf/Bounds.lean) proves that the resulting
inequality is the required score comparison.

## Check a competing symmetry

A domain leaf fixes a sign $\sigma$, a competing base $A_a$, an axial phase
$G_k$ and a choice $N=1$ or $N=(0,n)$ for the view half-turn. It checks

$$\sigma\langle N A_j(1,r) G_k,A_a\rangle>\|N\|\,\|A_j\|^2.$$

Fix the sign throughout the box. At a fixed view, the left side has the form
$C+\rho(a+b s_0+c s_1)$. The minimum of $m x$ on $[l-h,l+h]$ is
$m l-|m|h$. Apply this rule to both free face coordinates. Since
$\rho\ge 0$, their minima give the smallest coefficient of $\rho$.
Apply the same rule once more to minimize over the radial interval.

This leaves four tests, one for each corner of the viewing rectangle.
For any fixed rotation the score is affine in each viewing coordinate,
and the norm on the right is convex in each. Interpolating first in
one coordinate and then in the other proves the inequality throughout
the rectangle. [Corners.lean](Soundness/Leaf/Corners.lean) formalizes
this argument.

The checker scales both bases by $10^{10}$ and the phase by $2^{80}$.
The scaled phase has error at most $2^{10}$ in norm. The other factors
bound its effect on the score by $\|N\|\cdot4\cdot10^{20}\cdot 2^{10}$.
The checker adds $\|N\|\cdot10^{20}\cdot2^{20}$ to the threshold.
It checks positivity before squaring to remove the norm.
[Orbit.lean](Soundness/Leaf/Orbit.lean) justifies the margin and
[Domain.lean](Soundness/Leaf/Domain.lean) proves the integer test sound.

## Search and checking

[CayleySearch.lean](../CayleySearch.lean) evaluates the same polarized
numerator in floating point on the three basis vectors. For each unordered
pair of corners, including equal corners, this gives a matrix $N$ and
a polarized denominator $d$. If any $d\le 0$, the search subdivides the
box. Otherwise, for a candidate inner point $S$ and an outer vertex $T$,
the constraint on the normal $w$ is simply

$$w\cdot\left(\frac{NS}{d}-T\right)\ge 0.$$

The search clips a polygon in a plane of possible normals, using a
violated inequality as the next cut. It tries vertices first and then
points on segments between nearby projected vertices.

There are at most 36 pairs. When a box meets $\rho=0$, four corners
coincide, leaving five distinct lifts and 15 pairs. For a matched vertex,
pairing the zero-radius lift with itself gives equality for every normal.
The search skips that pair when looking for a strict margin. It uses
individual pair constraints. The integer checker tests the grouped
sums with the required rounding allowance.

[Leaf.lean](Checker/Leaf.lean) checks the resulting
integer witnesses. [Prove.lean](../CayleyKernel/Prove.lean) submits
subtrees of at most four leaves to the kernel by reflexivity and joins their
proofs. [Bridge.lean](Soundness/Bridge.lean) proves that the roots cover the required
poses. Neither the floating-point search nor a saved certificate is a
hypothesis of the final theorem.

## Size of the certificate

| Leaf | Count |
| --- | ---: |
| Inner vertex | 58,558 |
| Point on a segment | 20,107 |
| Better orbit score without a half-turn | 3,145 |
| Better orbit score with a half-turn | 4,278 |
| **Total** | **86,088** |

Of the vertex leaves, 3,261 handle contact.

## Text format

`lake exe cayleyCert export FILE` writes a `P2` header followed by 12
whitespace-separated preorder trees in [rootBox](Checker/Tree.lean) order.
Root $6j+f$ uses chart $j$ and face $f$. The coordinates in order are
$(u,v,s_0,s_1,\rho)$ with ranges $[0,1]^2\times[-1,1]^2\times[0,R_j]$,
where $R_0=17/16$ and $R_1=1$. For $i=\lfloor f/2\rfloor$, set
$d_i=(-1)^f$, $d_{i+1}=s_0$, $d_{i+2}=s_1$ with indices modulo three.
Use $r=\rho(d_x,d_y,d_z/2)$.

| Token | Meaning |
| --- | --- |
| `S<d>` | Bisect axis $d$ (0–4). Read the lower subtree, then the upper one. |
| `D<code>` | Exclude the box by an orbit comparison. |
| `W<i>:<j>:<k>:<topA>:<ax>:<ay>:<az>:<topB>:<bx>:<by>:<bz>` | Use $S=((8-k)v_i+k v_j)/8$ and two integer normals. |

The two `top` indices identify the outer vertices used in the support
checks. A vertex witness has $k=0$. A domain code is
$a+2k+30e+60b$ with base $a\in\{0,1\}$, phase $0\le k<15$,
half-turn bit $e$ and sign $\sigma=(-1)^b$. The axial rotation is $g_{2k}$.

To draw a witness at a particular view, compute $w_*$ as above. The plane
$w_*\cdot x=w_*\cdot QS$ passes through the transformed inner point,
contains the viewing direction, and has the entire outer hull on one side.
It projects to the separating line. Domain leaves have no such witness.
