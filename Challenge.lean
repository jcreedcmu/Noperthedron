module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.DeriveFintype

/-!
This file states our main theorem using only Mathlib imports, following the conventions
proposed on Zulip here:
https://leanprover.zulipchat.com/#narrow/channel/219941-Machine-Learning-for-Theorem-Proving/topic/Discussion.3A.20AI-written.20mathematical.20proofs/near/556956066

See also the Formal Conjectures version of the theorem statement:
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Paper/Rupert.lean

It also defines the Noperthedron's vertices ([SY25] §2.1), so that the specific result
`¬ IsRupert Noperthedron.exactVerts` can be stated with Mathlib imports alone.
-/

@[expose] public section

/-- Projects a vector from 3-space to 2-space by dropping the third coordinate. -/
def proj_xy {k : Type} (v : EuclideanSpace k (Fin 3)) : EuclideanSpace k (Fin 2) :=
  !₂[v 0, v 1]

/-- The Rupert Property for a convex polyhedron given as a finite set of vertices. -/
def IsRupert (vertices : Finset (EuclideanSpace ℝ (Fin 3))) : Prop :=
   ∃ inner_rotation ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
   ∃ inner_offset : EuclideanSpace ℝ (Fin 2),
   ∃ outer_rotation ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
   let hull := convexHull ℝ vertices
   let inner_shadow := { inner_offset + proj_xy (inner_rotation.toEuclideanLin p) | p ∈ hull }
   let outer_shadow := { proj_xy (outer_rotation.toEuclideanLin p) | p ∈ hull }
   inner_shadow ⊆ interior outer_shadow

/--
The main result we want to prove: there exists a convex polyhedron (represented as
a finite set of vertices) that does not have the Rupert Property.
-/
def ExistsNonRupertPolyhedron : Prop :=
  ∃ vs : Finset (EuclideanSpace ℝ (Fin 3)),
    (interior (convexHull ℝ vs : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty ∧
    ¬IsRupert vs

namespace Noperthedron

open Real

/--
Identifier for a Noperthedron vertex.
Corresponds to the point `(-1)^ℓ • Rz(2πk/15) (C i)`.
-/
structure VertexIndex : Type where
  k : Fin 15
  ℓ : Fin 2
  i : Fin 3
deriving Fintype

/-- The base point `C₁` of [SY25] §2.1. It has norm 1. -/
noncomputable
def C₁ : EuclideanSpace ℝ (Fin 3) := !₂[152024884 / 259375205, 0, 210152163 / 259375205]

/-- The base point `C₂` of [SY25] §2.1. -/
noncomputable
def C₂ : EuclideanSpace ℝ (Fin 3) :=
  !₂[6632738028 / 10^10, 6106948881 / 10^10, 3980949609 / 10^10]

/-- The base point `C₃` of [SY25] §2.1. -/
noncomputable
def C₃ : EuclideanSpace ℝ (Fin 3) :=
  !₂[8193990033 / 10^10, 5298215096 / 10^10, 1230614493 / 10^10]

/-- The three base points, indexed by `Fin 3`. -/
noncomputable
def Cpt : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![C₁, C₂, C₃]

/--
The vertex `(-1)^ℓ • Rz(2πk/15) (C i)`, where `Rz(θ)` is the rotation by `θ` about the
`z` axis, written out in coordinates.
-/
noncomputable
def exactVertex (idx : VertexIndex) : EuclideanSpace ℝ (Fin 3) :=
  let θ := 2 * π * (idx.k : ℝ) / 15
  let c := Cpt idx.i
  (-1) ^ idx.ℓ.val • !₂[cos θ * c 0 - sin θ * c 1, sin θ * c 0 + cos θ * c 1, c 2]

/-- The vertices of the Noperthedron. -/
noncomputable
def exactVerts : Finset (EuclideanSpace ℝ (Fin 3)) := Finset.image exactVertex Finset.univ

end Noperthedron

end

/-! ## The advertised statements -/

/-- The Noperthedron does not have the Rupert property. -/
public theorem noperthedron_not_rupert : ¬ IsRupert Noperthedron.exactVerts := by
  sorry

/-- There exists a convex polyhedron with nonempty interior that does not have the
Rupert property. -/
public theorem exists_not_rupert : ExistsNonRupertPolyhedron := by
  sorry
