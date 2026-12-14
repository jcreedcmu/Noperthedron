# A projective proof of the Noperthedron theorem

Run `lake build` to search and kernel-check all 15 roots and prove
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
is the half-turn about the viewing ray. Choose a representative maximizing

$$F(Q)=\max\{\operatorname{tr}(Q),\operatorname{tr}(\tau^\mathsf{T}Q)-1/8\}.$$

Here $\tau$ is minus the reflection in the vertical plane through $C_3$.
It permutes the 30 copies of $C_3$, which determine the shadow near the
pole. The two terms of $F$ select representatives near the two alignments
$I$ and $\tau$. The bias favors $I$ when both alignments are available.

Now choose the chart base $B_j$ maximizing $\operatorname{tr}(B_j^\mathsf{T}Q)$.
The first four bases are the identity and the three coordinate half-turns.
The fifth is $\tau$. [The chart lemma](Soundness/Reduction/Reduced.lean)
gives $Q=B_j\operatorname{Cay}(r)$ with $\|r\|_\infty\le 1$ in charts
0–3 and $\|r\|_\infty\le 2$ in chart 4.

In charts 0 and 4 write $r=\rho c$ with $\rho=\|r\|_\infty$ and $c$ on
one of the six faces of the unit cube. This gives six root boxes per
alignment and one for each remaining chart, making 15 in all.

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
vertex at zero radius. There the test uses the displacement after removing
the radial factor, so the proof never divides by a possibly zero radius.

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

The checker bounds the score of the bracket after applying $B_j$.
Multiplying back by $2\rho\ge 0$ proves the desired non-strict inequality.

## Check the remaining inequalities

The half-turn about the viewing ray is

$$H(n)=\frac{2nn^\mathsf{T}-(n\cdot n)I}{n\cdot n}.$$

Its denominator is positive. Clearing it gives polynomials of degree at most
two in each viewing coordinate, even in the symmetry tests.
[Orbit.lean](Soundness/Leaf/Orbit.lean) identifies the exact polynomial with the difference
of rotation scores. [Domain.lean](Soundness/Leaf/Domain.lean) bounds the table errors.
All polynomial tests use the same quadratic Bernstein bound.

[CayleySearch.lean](../CayleySearch.lean) searches in floating point.
For each candidate $S$ it clips a polygon in a plane of possible normals,
using a violated inequality as the next cut. It tries vertices first and
then points on segments between nearby projected vertices.
[Leaf.lean](Checker/Leaf.lean) checks the resulting
integer witnesses. [Prove.lean](../CayleyKernel/Prove.lean) submits
subtrees of at most 16 leaves to the kernel by reflexivity and joins their
proofs. [Bridge.lean](Soundness/Bridge.lean) proves that the roots cover the required
poses. Neither the floating-point search nor a saved certificate is a
hypothesis of the final theorem.

## Size of the certificate

| Leaf | Count |
| --- | ---: |
| Inner vertex | 60,802 |
| Point on a segment | 20,610 |
| Better chart | 299 |
| Better orbit score without a half-turn | 5,026 |
| Better orbit score with a half-turn | 4,710 |
| **Total** | **91,447** |

Of the vertex leaves, 4,907 handle contact. The 16 workers check a total
of 9,949 subtrees by reflexivity before joining the results.

The half-turn introduces four extra powers of the dyadic denominator.
Using the full 80 fractional bits of the symmetry table made 548 half-turn
leaves exceed the usual coefficient norm limit. For these symmetry tests
the checker rounds the table to 60 fractional bits. Rounding to nearest
adds at most $2^{-61}$ to the table error of at most $2^{-71}$, keeping
the total below $2^{-60}$. [Orbit.lean](Soundness/Leaf/Orbit.lean) proves this bound.
The largest half-turn coefficient norm bound drops from 297 to 277 bits.
This lets all tests use 288-bit slots and a single Bernstein bound with a $2^{278}$ norm guard.

## Text format

`lake exe cayleyCert export FILE` writes a `P1` header followed by 15
whitespace-separated preorder trees in [rootBox](Checker/Tree.lean) order.
The first two coordinates of every root range over the unit square.
Each child inherits its parent's chart and face.

| Token | Meaning |
| --- | --- |
| `S<d>` | Bisect axis $d$ (0–4). Read the lower subtree, then the upper one. |
| `D<code>` | Exclude the box by a chart or orbit comparison. |
| `W<i>:<j>:<k>:<topA>:<ax>:<ay>:<az>:<topB>:<bx>:<by>:<bz>` | Use $S=((8-k)v_i+k v_j)/8$ and two integer normals. |

The two `top` indices identify the outer vertices used in the support
checks. A vertex witness has $k=0$. For codes 2–6, compare against
chart `code - 2`. For codes 7–66, put `m = code - 7`. Use the half-turn
when `m >= 30`, rotation index `(m / 2) % 15` (integer division), and
the identity or $\tau$ term of the score for even or odd `m`, respectively.

To draw a witness at a particular view, compute $w_*$ as above. The plane
$w_*\cdot x=w_*\cdot QS$ passes through the transformed inner point,
contains the viewing direction, and has the entire outer hull on one side.
It projects to the separating line. Domain leaves have no such witness.
