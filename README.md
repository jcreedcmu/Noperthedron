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

[The design notes](Cayley/DESIGN.md) explain the reduction and the case analysis.

1. **Reduce the geometry.** [Shadow.lean](Cayley/Soundness/Reduction/Shadow.lean)
   uses central symmetry to eliminate the translation.
   [Reduced.lean](Cayley/Soundness/Reduction/Reduced.lean) uses rotational symmetries
   and five Cayley charts to restrict the remaining possibilities.
   [Main.lean](Cayley/Soundness/Main.lean) shows that 15 boxes cover them.
2. **Find a certificate.** [CayleySearch.lean](CayleySearch.lean) uses floating-point
   arithmetic to search for a tree of subdivisions. Each leaf gives either a reason
   the box lies outside the reduced domain or a direction showing that an inner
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

The current Lean search produces 15 certificate trees with **176,779 leaves** in total.
Each worker searches its piece independently, so the order in which workers
finish does not affect the trees.

| Node type | Count | Role |
| --- | ---: | --- |
| Split (`split`) | 176,764 | Bisect a box along one coordinate. |
| Gap leaf (`gap`) | 123,400 | Separate an inner vertex from the interior of the outer shadow. |
| Blended gap leaf (`blend`) | 24,167 | Use a point on a segment between two inner vertices instead. |
| Domain leaf (`dom`) | 29,212 | Exclude a box outside the reduced domain. |
| **All nodes** | **353,543** | |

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

With the soundness proof and dependencies already built, a 16-core run took
4 min 51 s to search and kernel-check all 15 roots. Peak memory sampled across
the build processes was 4.43 GiB (proportional set size on Linux).

The final module prints the axioms of the theorem.

```
'Cayley.Kernel.exists_not_rupert' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Build options

CI builds the general soundness proof and runs the search and kernel checker
on one small root box. Run `lake build` locally to check all 15 roots and the
final theorem.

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

To get a text file for the `noperthedron-video` visualizer, run

```sh
lake exe cayleyCert export .cayley-data/cayley_cover.txt
lake exe cayleyCert check .cayley-data/cayley_cover.txt
```

The first command runs the same Lean search as the proof and writes all 15 trees
in [preorder](Cayley/DESIGN.md#text-format). The second runs the integer checker
natively. The kernel proof is independent of the file. The visualizer reads
`cayley_cover.txt` from its project root.

For search statistics without writing a file, run `lake exe cayleyCert search`.
Append a root index (0–14) to search a single root. To inspect one pose, run
`lake exe cayleyCert probe 5 0.25 0.1 -0.1 0.3 0.15`. The five numbers after
the root index are coordinates in that [root box](Cayley/Checker/Tree.lean).
The reported edge violation is a floating-point estimate.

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
