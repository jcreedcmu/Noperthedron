# Noperthedron

This project formally proves that the Noperthedron of
["A convex polyhedron without Rupert's property"](https://arxiv.org/abs/2508.18475)
by Jakob Steininger & Sergey Yurkevich (`[SY25]`) does not
"[fit through itself](https://en.wikipedia.org/wiki/Prince_Rupert%27s_cube)".

<p align="center">
<img src="./home_page/assets/noperthedron.png" width="200" alt="noperthedron">
</p>

The proof is written in Lean 4 and depends only on the three standard axioms `[propext, Classical.choice, Quot.sound]`.

Unlike the proof from [SY25], this one uses Cayley coordinates (closely related to quaternions)
to parametrize rotations.
Doing so sidesteps the need for much of [SY25]'s more intricate trigonometry and vector calculus.
Poses near the aligned configurations are handled via an "exact
blow-up" instead of the Local Theorem of [SY25].

An earlier proof that follows [SY25] closely is preserved at the tag
[`lean-v4.35.0`](https://github.com/jcreedcmu/Noperthedron/tree/lean-v4.35.0).

## Statement

[Noperthedron/MainTheorem.lean](Noperthedron/MainTheorem.lean) defines the Rupert
property and the existence statement using only Mathlib imports. A polyhedron
has the Rupert property if the projection of one rotated copy can be translated
strictly inside the projection of another.
[Noperthedron/Vertices/Exact.lean](Noperthedron/Vertices/Exact.lean) defines the
vertices of the Noperthedron. [CayleyKernel/Main.lean](CayleyKernel/Main.lean)
proves that this particular polyhedron lacks the Rupert property and thus
establishes the existence result.

After building the project, you can check both statements in Lean.

```lean
import CayleyKernel.Main

#check (Cayley.Kernel.noperthedron_not_rupert : ¬ IsRupert Noperthedron.exactVerts)
#check (Cayley.Kernel.exists_not_rupert : ExistsNonRupertPolyhedron)
#print axioms Cayley.Kernel.exists_not_rupert
```

## How the proof fits together

The key observation is that the orientation of the screen axes doesn't
affect containment. Two [projective coordinates](Cayley/Soundness/Reduction/Projective.lean)
describe the line of sight, and three Cayley coordinates describe the
relative rotation of the two copies.

For a whole box of poses, we can often find one inner point and **two
fixed normals**. Along either normal, the inner point has a positive score
at least as high as every outer vertex. The normals point to opposite sides
of the screen, so a positive combination lies in the screen and preserves
the inequalities. Its positive score guarantees a nonzero direction.
This gives a separating line that can turn as the view changes.
The [design notes](Cayley/DESIGN.md) derive the formula and explain how
factoring out the radial coordinate handles contact at exact alignment.

1. **Reduce the geometry.** [Shadow.lean](Cayley/Soundness/Reduction/Shadow.lean)
   uses central symmetry to eliminate the translation.
   [Reduced.lean](Cayley/Soundness/Reduction/Reduced.lean) uses rotational symmetries
   and five Cayley charts to restrict the remaining possibilities.
   [Bridge.lean](Cayley/Soundness/Bridge.lean) shows that 15 boxes cover them.
2. **Find a certificate.** [CayleySearch.lean](CayleySearch.lean) uses floating-point
   arithmetic to search for a tree of subdivisions. Each leaf gives either a reason
   the box lies outside the reduced domain or two normals showing that an inner
   point cannot project strictly inside the outer shadow. That point can be a
   vertex or a point on a segment between two vertices.
3. **Check the certificate.** The [checker](Cayley/Checker/) uses exact integer
   arithmetic and imports no Mathlib modules.
   [Leaf.lean](Cayley/Checker/Leaf.lean) checks the individual witnesses.
   [Tree.lean](Cayley/Checker/Tree.lean) defines what it means for a box to have an
   accepted tree. [Prove.lean](CayleyKernel/Prove.lean) asks the kernel to check
   subtrees of at most 16 leaves by reflexivity, then combines the results using
   `certified_split`.
4. **Connect the checks to the geometry.** The [soundness proof](Cayley/Soundness/)
   bounds the errors in the [integer tables](Cayley/Soundness/Tables/), verifies
   the [packed polynomial bounds](Cayley/Soundness/Pack/) and proves that
   [each leaf test](Cayley/Soundness/Leaf/) rules out a Rupert pose.
   [`Cayley.kernel_sound`](Cayley/Soundness/Main.lean) applies this result to
   the 15 root boxes.

`Cayley/Soundness/Reduction/CayleyMatrix.lean` is ported from
[NopertTriakisTetrahedron](https://github.com/dwrensha/NopertTriakisTetrahedron) (Apache-2.0).

### Size of the case analysis

The search produced 15 trees with **91,447 leaves** in a reference run.
The 91,432 internal nodes bisect boxes along a single coordinate.

| Leaf | Count | What it proves |
| --- | ---: | --- |
| Vertex witness | 60,802 | An inner vertex projects outside the interior of the outer shadow. |
| Segment witness | 20,610 | A point between two inner vertices projects outside that interior. |
| Domain | 10,035 | A better chart or orbit representative exists. |

## Building

[Install Lean](https://lean-lang.org/install/manual/), clone this project, then run

```sh
lake exe cache get
lake build
```

`lake build` runs the search and checks the proof through
`Cayley.Kernel.exists_not_rupert`. Lake compiles the Lean search to native code.
Each worker searches one piece of a root box at a time and constructs the
proof terms in memory. No separate certificate files or generated Lean sources
are needed.

The final module prints the axioms of the theorem.

```
'Cayley.Kernel.exists_not_rupert' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Build performance

A clean `lake build` took **2 min 3 s** on a 16-core machine with Lean 4.36.0
and the default 16 threads. The run started with an empty project build
directory and reused compiled dependencies. It included compiling the search,
finding witnesses, proving soundness and kernel-checking all 15 roots.
Peak memory was **4.83 GiB**, measured by sampling the sum of Linux
proportional set sizes across build processes every three seconds.

### Build options

CI builds the general soundness proof and checks one root. Run `lake build`
locally to check all 15 roots.

* `lake build Cayley` builds the general soundness theorem without running the case analysis.
* `lake build CayleyKernel.Main` includes the case analysis. Lake caches each of the
  16 batches separately.
* On a machine with less memory, build the batches in smaller groups. For example,
  these Bash commands run up to four case-analysis workers at once, then reuse
  their results in the full build.

```bash
lake build +CayleyKernel.Batch{0..3}
lake build +CayleyKernel.Batch{4..7}
lake build +CayleyKernel.Batch{8..11}
lake build +CayleyKernel.Batch{12..15}
lake build
```

### Exporting a certificate

To export and validate the projective certificate, run

```sh
lake exe cayleyCert export .cayley-data/projective_cover.txt
lake exe cayleyCert check .cayley-data/projective_cover.txt
```

The first command runs the same Lean search as the proof and writes all 15 trees
in [preorder](Cayley/DESIGN.md#text-format). The second runs the integer checker
natively. The kernel proof is independent of the file. The `P1` format uses new
view coordinates and two 3D normals per witness. The existing
`noperthedron-video/cayley-visualizer` reader needs an update to use it.

For search statistics without writing a file, run `lake exe cayleyCert search`.
Append a root index (0–14) to search a single root. To inspect one pose, run
`lake exe cayleyCert probe 5 0.25 0.1 -0.1 0.3 0.15`. The five numbers after
the root index are coordinates in that [root box](Cayley/Checker/Tree.lean).
The reported edge violation is relative to the support of the outer shadow
and uses floating-point arithmetic.

## Blueprint

The [blueprint](blueprint/src) describes the mathematics and links the proofs to
their Lean declarations. To build it locally, first run `lake build`. Install
[leanblueprint and its Graphviz dependencies](https://github.com/PatrickMassot/leanblueprint#installation)
and a TeX distribution with `latexmk` and [XeLaTeX](blueprint/src/latexmkrc).
From the repository root, run

```sh
leanblueprint all      # Build the PDF and HTML and check the Lean declaration names
leanblueprint serve    # Serve the HTML locally
```
