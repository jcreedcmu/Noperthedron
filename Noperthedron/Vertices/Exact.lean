module

public import Mathlib.Tactic.Positivity.Finset
public import Noperthedron.Bounding.OpNorm
public import Noperthedron.PointSym
public import Noperthedron.Vertices.Index

@[expose] public section

/-!
This file covers [SY25] §2.1, defining the Noperthedron vertices.

## Main definitions

- `Noperthedron.exactVertex`: The exact Noperthedron vertices, as a function
  from `Noperthedron.VertexIndex` to `ℝ³`.

- `Noperthedron.exactVerts`: The vertices as a `Finset`, and `Noperthedron.exactHull`,
  their convex hull.

-/

open scoped Matrix

namespace Noperthedron

open Real

noncomputable
def C1R : ℝ³ := !₂[152024884 / 259375205, 0, 210152163 / 259375205]

noncomputable
def C2R : ℝ³ := !₂[6632738028 / 10^10, 6106948881 / 10^10, 3980949609 / 10^10]

noncomputable
def C3R : ℝ³ := !₂[8193990033 / 10^10, 5298215096 / 10^10, 1230614493 / 10^10]

theorem c1_norm_one : ‖C1R‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have lez : 0 ≤ ∑ i, ‖C1R i‖ ^ 2 := by positivity
  rw [← Real.sq_sqrt lez]
  simp only [Real.norm_eq_abs, sq_abs]
  unfold C1R
  simp only [Fin.sum_univ_three, Matrix.cons_val]
  norm_num

theorem c2_norm_bound : ‖C2R‖ ∈ Set.Ioo (98/100) (99/100) := by
  rw [EuclideanSpace.norm_eq]
  constructor
  · refine lt_sqrt_of_sq_lt ?_
    simp only [Real.norm_eq_abs, sq_abs]
    unfold C2R
    simp only [Fin.sum_univ_three, Matrix.cons_val]
    norm_num
  · refine (sqrt_lt' (by norm_num)).mpr ?_
    simp only [Real.norm_eq_abs, sq_abs]
    unfold C2R
    simp only [Fin.sum_univ_three, Matrix.cons_val]
    norm_num

theorem c2_norm_le_one : ‖C2R‖ ≤ 1 := by
  grw [c2_norm_bound.2]
  norm_num

theorem c3_norm_bound : ‖C3R‖ ∈ Set.Ioo (98/100) (99/100) := by
  rw [EuclideanSpace.norm_eq]
  constructor
  · refine lt_sqrt_of_sq_lt ?_
    simp only [Real.norm_eq_abs, sq_abs]
    unfold C3R
    simp only [Fin.sum_univ_three, Matrix.cons_val]
    norm_num
  · refine (sqrt_lt' (by norm_num)).mpr ?_
    simp only [Real.norm_eq_abs, sq_abs]
    unfold C3R
    simp only [Fin.sum_univ_three, Matrix.cons_val]
    norm_num

theorem c3_norm_le_one : ‖C3R‖ ≤ 1 := by
  grw [c3_norm_bound.2]
  norm_num

noncomputable
def Cpt : Fin 3 → ℝ³ := ![C1R, C2R, C3R]

/-- The vertex `(-1)^ℓ • Rz(2πk/15) (C i)`, written out in coordinates. -/
noncomputable
def exactVertex (idx : VertexIndex) : ℝ³ :=
  let θ := 2 * π * (idx.k : ℝ) / 15
  let c := Cpt idx.i
  (-1) ^ idx.ℓ.val • !₂[cos θ * c 0 - sin θ * c 1, sin θ * c 0 + cos θ * c 1, c 2]

lemma exactVertex_eq_vec (k : Fin 15) (ℓ : Fin 2) (i : Fin 3) :
    let θ := 2 * π * (k : ℝ) / 15
    exactVertex ⟨k, ℓ, i⟩ =
      (-1)^ℓ.val •
        !₂[cos θ * Cpt i 0 - sin θ * Cpt i 1,
           sin θ * Cpt i 0 + cos θ * Cpt i 1,
           Cpt i 2] := rfl

lemma exactVertex_eq_RzL (idx : VertexIndex) :
    exactVertex idx = (-1)^idx.ℓ.val • RzL (2 * π * (idx.k : ℝ) / 15) (Cpt idx.i) := by
  simp only [exactVertex, Int.reduceNeg, RzL, Matrix.toEuclideanLin, Matrix.toLpLin, Rz_mat,
    LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap', LinearEquiv.arrowCongr_apply,
    LinearEquiv.symm_symm, WithLp.linearEquiv_apply, AddEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe,
    EquivLike.coe_coe, WithLp.addEquiv_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
    Matrix.cons_mulVec, Matrix.cons_dotProduct, Matrix.vecHead, Fin.isValue, Matrix.vecTail, Nat.succ_eq_add_one,
    Nat.reduceAdd, Function.comp_apply, Fin.succ_zero_eq_one, neg_mul, Fin.succ_one_eq_two,
    zero_mul, Matrix.dotProduct_of_isEmpty, add_zero, one_mul, zero_add, Matrix.empty_mulVec,
    WithLp.linearEquiv_symm_apply, Equiv.invFun_as_coe, AddEquiv.coe_toEquiv_symm,
    WithLp.addEquiv_symm_apply]
  ring_nf

noncomputable
def exactVerts : Finset ℝ³ := Finset.image exactVertex Finset.univ

theorem exactVerts_pointsym : PointSym (exactVerts : Set ℝ³) := by
  intro x hx
  simp only [exactVerts, Finset.coe_image, exactVertex, Int.reduceNeg,
    Finset.coe_univ, Set.image_univ, Set.mem_range] at *
  obtain ⟨y, hy⟩ := hx
  obtain ⟨k, ℓ, i⟩ := y
  exact ⟨⟨k, 1 - ℓ, i⟩, by rw [← hy]; fin_cases ℓ <;> simp [neg_smul]⟩

noncomputable
abbrev exactHull : Set ℝ³ := convexHull ℝ exactVerts

lemma exactVertex_norm_le_one (j : VertexIndex) : ‖exactVertex j‖ ≤ 1 := by
  rw [exactVertex_eq_RzL]
  simp only [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [Bounding.Rz_preserves_norm]
  generalize h : j.i = s
  fin_cases s
  · simp [Cpt, c1_norm_one]
  · simp [Cpt, c2_norm_le_one]
  · simp [Cpt, c3_norm_le_one]

/--
The noperthedron is pointsymmetric.
-/
theorem exactHull_pointSym : PointSym exactHull :=
  hull_preserves_pointsym exactVerts_pointsym

end Noperthedron
end
