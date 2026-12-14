module

public import Cayley.Soundness.Leaf.Bounds

@[expose] public section

namespace Cayley.Projective
set_option exponentiation.threshold 1024
open Cayley.Pack Cayley.Checker Noperthedron Matrix
open scoped Matrix

noncomputable def units (a : Normal) (x : V) := (2 : ℝ)^80 * weight a x

theorem units_sub (a : Normal) (x y : V) : units a (x-y) = units a x - units a y := by
  rw [units, weight_sub, mul_sub]; rfl

theorem units_table (a : Normal) (t : ℕ) :
    units a (vR t) = (( (vt t).1 * a.x + (vt t).2.1 * a.y + (vt t).2.2 * a.z : ℤ) : ℝ) := by
  simp [units,weight,vec,vR,sR,svec,dotProduct,Fin.sum_univ_three]
  ring

theorem score_top (a : Normal) (ht : a.top < 90) : units a (vR a.top) = a.score := by
  rw [units_table,Normal.score,vS_eq _ ht]
  congr 1
  ring

theorem scores {a : Normal} {p : Bool} (ok : supports a p = true) :
    a.top < 90 ∧ (a.err:ℝ) < a.score ∧ ∀ t < 90, (p = true → t ≠ a.top) →
    units a (vR t) ≤ a.score - (if p then 2*(a.err:ℝ) else 0) := by
  simp only [supports,Bool.and_eq_true,Nat.blt_eq,decide_eq_true_eq,Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨htop,hpos⟩,h1⟩,h2⟩,hm⟩ := ok
  refine ⟨htop, by exact_mod_cast hpos, ?_⟩
  intro t ht hn
  have h := congrArg (fun x : ℕ => x.testBit (320*t+319)) hm
  have ex : (if p then Nat.shiftLeft 1 (320*a.top+319) else 0).testBit (320*t+319) = false := by
    split
    · have ne := Ne.symm (hn ‹_›)
      change (1 <<< _ : ℕ).testBit _ = _
      simp [Nat.shiftLeft_eq, ne]
    · simp
  change ((_ &&& signT) ||| _ : ℕ).testBit _ = _ at h
  simp only [Nat.testBit_lor, Nat.testBit_land, ex, testBit_signT ht, Bool.and_true,
    Bool.or_false] at h
  let q := a.score - (if p then 2*a.err else 0)
  have hb := quick_bit q a.x a.y a.z h1 h2 ht h
  simp only [sub_nonneg,q] at hb
  rw [units_table]
  split_ifs at hb ⊢ <;> exact_mod_cast hb

theorem err_nonneg (a : Normal) : 0 ≤ (a.err:ℝ) := by
  simp only [Normal.err,p2]
  positivity

theorem err_bound (a : Normal) {m : ℝ} {e : V} (he : ∀ i, |e i| ≤ m * (1/2^60)) :
    |units a e| ≤ m * (a.err:ℝ) := by
  simp [units,weight,vec,dotProduct,Fin.sum_univ_three,abs_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans (abs_add_le _ _)
    (add_le_add_left (abs_add_le _ _) _)) (by positivity)) ?_
  rw [abs_mul,abs_mul,abs_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (he 0) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (he 1) (abs_nonneg _)))
    (mul_le_mul_of_nonneg_left (he 2) (abs_nonneg _))) (by positivity)) ?_
  simp [Normal.err,p2]
  exact le_of_eq (by ring)

theorem point_err {i j k : ℕ} (hi : i < 90) (hj : j < 90) (hk : k ≤ 8) :
    ∀ l, |((innerPt i j k).ofLp - sR (point i j k)) l| ≤ 1/2^60 := by
  by_cases hz : k = 0
  · subst k
    simpa [innerPt,point,vS_eq _ hi,vtx,vR] using vR_err hi
  · rw [point, ite_eq_right hz]
    exact blendS_err hi hj hk

end Cayley.Projective

end
