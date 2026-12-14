module

public import Cayley.Soundness.Reduction.Projective
public import Cayley.Soundness.Leaf.Semantics

@[expose] public section

namespace Cayley.Projective
open Cayley.Checker Matrix
open scoped Matrix

/-- A support calculation for one interval. -/
private theorem lower (m u c h : ℝ) (hu : |u-c| ≤ h) :
    m * c - |m| * h ≤ m * u := by
  have h1 := mul_le_mul_of_nonneg_left hu (abs_nonneg m)
  rw [← abs_mul] at h1
  linarith [(abs_le.mp h1).1]

/-- The sign test first minimizes over the second coordinate, then the first.
The order uses only the nonnegativity of the first coordinate. -/
private theorem view_lower (x y z U u v c h e k : ℝ) (hU : 0 < U) (hu : 0 ≤ u)
    (hu' : |U * u - c| ≤ h) (hv' : |U * v - e| ≤ k)
    (p : let m := 128 * U * (x-z) + 57 * y * (if y < 0 then e+k else e-k)
         0 < 128*U*U*z + m*c - |m| * h) :
    0 < view u v ⬝ᵥ ![x,y,z] := by
  let m := 128 * U * (x-z) + 57 * y * (if y < 0 then e+k else e-k)
  have hm : m ≤ 128*U*(x-z) + 57*y*(U*v) := by
    unfold m
    refine add_le_add_right ?_ _
    split
    · exact mul_le_mul_of_nonpos_left (by linarith [(abs_le.mp hv').2]) (by linarith)
    · exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hv').1]) (by linarith)
  have h1 := lower m _ _ _ hu'
  have h2 := mul_le_mul_of_nonneg_right hm (mul_nonneg hU.le hu)
  change 0 < 128*U*U*z + m*c - |m| * h at p
  apply pos_of_mul_pos_right _ (show 0 ≤ 128*U*U by positivity)
  simp [view, dotProduct, Fin.sum_univ_three]
  linarith only [p, h1, h2]

theorem viewOK_sound {b : Box} {X : Fin 5 → ℝ} (hx : X ∈ b.pts) (hu : 0 ≤ X 0)
    (x y z : ℤ) (ok : viewOK b x y z = true) :
    0 < view (X 0) (X 1) ⬝ᵥ ![(x:ℝ),y,z] := by
  apply view_lower _ _ _ (2^b.K) _ _ _ _ _ _ (by positivity) hu (hx 0) (hx 1)
  simp only [viewOK, decide_eq_true_eq, p2, Int.natCast_natAbs] at ok
  dsimp only
  split_ifs at * <;> first | exact_mod_cast ok | norm_cast at *
end Cayley.Projective

end
