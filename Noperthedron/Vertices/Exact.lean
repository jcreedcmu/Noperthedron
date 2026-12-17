module

public import Mathlib.Tactic.Positivity.Finset
public import Noperthedron.Bounding.OpNorm
public import Noperthedron.MainTheorem
public import Noperthedron.PointSym

@[expose] public section

/-!
This file covers [SY25] §2.1: basic facts about the Noperthedron vertices
`Noperthedron.exactVertex` and `Noperthedron.exactVerts`, which are defined in
`Noperthedron.MainTheorem` so that the main theorem can be stated with Mathlib imports alone.

## Main definitions

- `Noperthedron.exactHull`: the convex hull of the vertices.

-/

open scoped Matrix

namespace Noperthedron

open Real

theorem C₁_norm_one : ‖C₁‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have lez : 0 ≤ ∑ i, ‖C₁ i‖ ^ 2 := by positivity
  rw [← Real.sq_sqrt lez]
  simp only [Real.norm_eq_abs, sq_abs]
  unfold C₁
  simp only [Fin.sum_univ_three, Matrix.cons_val]
  norm_num

theorem C₂_norm_bound : ‖C₂‖ ∈ Set.Ioo (98/100) (99/100) := by
  rw [EuclideanSpace.norm_eq]
  constructor
  · refine lt_sqrt_of_sq_lt ?_
    simp only [Real.norm_eq_abs, sq_abs]
    unfold C₂
    simp only [Fin.sum_univ_three, Matrix.cons_val]
    norm_num
  · refine (sqrt_lt' (by norm_num)).mpr ?_
    simp only [Real.norm_eq_abs, sq_abs]
    unfold C₂
    simp only [Fin.sum_univ_three, Matrix.cons_val]
    norm_num

theorem C₂_norm_le_one : ‖C₂‖ ≤ 1 := by
  grw [C₂_norm_bound.2]
  norm_num

theorem C₃_norm_bound : ‖C₃‖ ∈ Set.Ioo (98/100) (99/100) := by
  rw [EuclideanSpace.norm_eq]
  constructor
  · refine lt_sqrt_of_sq_lt ?_
    simp only [Real.norm_eq_abs, sq_abs]
    unfold C₃
    simp only [Fin.sum_univ_three, Matrix.cons_val]
    norm_num
  · refine (sqrt_lt' (by norm_num)).mpr ?_
    simp only [Real.norm_eq_abs, sq_abs]
    unfold C₃
    simp only [Fin.sum_univ_three, Matrix.cons_val]
    norm_num

theorem C₃_norm_le_one : ‖C₃‖ ≤ 1 := by
  grw [C₃_norm_bound.2]
  norm_num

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
  · simp [Cpt, C₁_norm_one]
  · simp [Cpt, C₂_norm_le_one]
  · simp [Cpt, C₃_norm_le_one]

/--
The noperthedron is pointsymmetric.
-/
theorem exactHull_pointSym : PointSym exactHull :=
  hull_preserves_pointsym exactVerts_pointsym

end Noperthedron
end
