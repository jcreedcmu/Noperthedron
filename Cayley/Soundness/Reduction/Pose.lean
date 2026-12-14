module

public import Cayley.Soundness.Reduction.Moves
public import Cayley.Soundness.Reduction.CayleyMatrix

@[expose] public section

/-!
# Chart bases and the orbit score
-/

namespace Cayley

open Noperthedron Real
open scoped Matrix

/-- The Cayley rotation of a vector. -/
noncomputable def cayV (r : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := cayleyMatrix (r 0) (r 1) (r 2)

/-- `C3 = (x', y', ·) · 10⁻¹⁰`. -/
def c3xR : ℝ := 8193990033
def c3yR : ℝ := 5298215096
def kapR : ℝ := c3xR ^ 2 + c3yR ^ 2

/-- `τ`: minus the reflection in the vertical plane through `C3`. -/
noncomputable def tauR : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(c3xR ^ 2 - c3yR ^ 2) / kapR, -(2 * c3xR * c3yR) / kapR, 0;
     -(2 * c3xR * c3yR) / kapR, (c3xR ^ 2 - c3yR ^ 2) / kapR, 0;
     0, 0, -1]

/-- The chart bases: the Klein four-group and `τ`. -/
noncomputable def chartB : ℕ → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => !![1, 0, 0; 0, 1, 0; 0, 0, 1]
  | 1 => !![1, 0, 0; 0, -1, 0; 0, 0, -1]
  | 2 => !![-1, 0, 0; 0, 1, 0; 0, 0, -1]
  | 3 => !![-1, 0, 0; 0, -1, 0; 0, 0, 1]
  | _ => tauR

/-- The orbit score `F(X) = max(tr X, tr(τᵀX) − 1/8)`. -/
noncomputable def Fsc (X : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  max (Matrix.trace X) (Matrix.trace (tauRᵀ * X) - 1 / 8)

/-- The relative rotation in chart `j`. -/
noncomputable def Qm (j : ℕ) (r : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := chartB j * cayV r

/-! ## Orthogonality -/

theorem mem_SO3_iff' (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ↔ A * Aᵀ = 1 ∧ A.det = 1 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]

theorem tauR_mem_SO3 : tauR ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_SO3_iff']
  have hk : kapR ≠ 0 := by unfold kapR c3xR c3yR; norm_num
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tauR, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;>
      unfold kapR <;> ring
  · simp [tauR, Matrix.det_fin_three]
    field_simp
    unfold kapR; ring

theorem chartB_mem_SO3 (j : ℕ) : chartB j ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rcases j with _ | _ | _ | _ | j
  all_goals first
    | exact tauR_mem_SO3
    | (rw [mem_SO3_iff']; constructor
       · ext i k; fin_cases i <;> fin_cases k <;>
           simp [chartB, Matrix.mul_apply, Fin.sum_univ_three]
       · simp [chartB, Matrix.det_fin_three])

theorem ZR_mem_SO3 : ZR ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_SO3_iff']
  exact ⟨by ext a b; fin_cases a <;> fin_cases b <;>
      simp [ZR, Matrix.mul_apply, Fin.sum_univ_three],
    by simp [ZR, Matrix.det_fin_three]⟩

theorem cayV_mem_SO3 (r : Fin 3 → ℝ) : cayV r ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  cayleyMatrix_mem_SO3 _ _ _

theorem SO3_mul_transpose {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : A * Aᵀ = 1 :=
  ((mem_SO3_iff' A).1 h).1

theorem SO3_transpose_mul {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Aᵀ * A = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp h).1

theorem SO3_transpose_mem {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Aᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_SO3_iff', Matrix.transpose_transpose, Matrix.det_transpose]
  exact ⟨SO3_transpose_mul h, ((mem_SO3_iff' A).1 h).2⟩

end Cayley

end
