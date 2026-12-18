module

public import Cayley.Soundness.Leaf.Semantics
public import Cayley.Soundness.Leaf.VertexTables

@[expose] public section

/-!
# Packed support scores and vertex interpolation
-/

namespace Cayley

open Cayley.Pack

set_option exponentiation.threshold 1024

open Cayley.Checker Noperthedron
open scoped Matrix

/-! ## The vertex table -/

/-- An integer point over `2^80` as a real vector. -/
noncomputable def sR (S : ℤ × ℤ × ℤ) : Fin 3 → ℝ := fun i => svec S i / 2 ^ 80

/-- The tabulated vertex as a real vector. -/
noncomputable def vR (t : ℕ) : Fin 3 → ℝ := sR (vt t)

/-- Rounding to the vertex grid costs at most half a step of size `2⁻⁷⁷`. -/
theorem vertexCoord_err (x : ℝ) (a : ℤ) (ha : |x - (a : ℝ) / 2 ^ 160| ≤ 1 / 2 ^ 61) :
    |x - (vertexCoord a : ℝ) / 2 ^ 80| ≤ 1 / 2 ^ 60 := by
  have h : |a - vertexCoord a * 2 ^ 80| ≤ 2 ^ 82 := by
    unfold vertexCoord
    rw [abs_le]
    constructor <;> omega
  have hr : |(a : ℝ) - vertexCoord a * 2 ^ 80| ≤ 2 ^ 82 := by exact_mod_cast h
  rw [abs_le] at ha hr ⊢
  constructor <;> linarith

theorem vR_err {t : ℕ} (ht : t < 90) : ∀ i, |(vtx t - vR t) i| ≤ 1 / 2 ^ 60 := fun i => by
  have h := vertex_approx t ht i
  fin_cases i <;> exact vertexCoord_err _ _ h

/-! ## Packed support comparisons -/

/-- Linearity gives all 90 differences in one dot product. The common
coordinate offset cancels before the sign test. -/
theorem quick_bit (q x y z : ℤ) {exempt t : ℕ}
    (hs : q.natAbs + 2^81 * (x.natAbs + y.natAbs + z.natAbs) < 2^127)
    (ok : ((quickV q x y z + signT).toNat &&& signT) ||| exempt = signT)
    (ht : t < 90) (he : exempt.testBit (128*t+127) = false) :
    (vt t).1 * x + (vt t).2.1 * y + (vt t).2.2 * z ≤ q := by
  let g (j : ℕ) := q - ((vt j).1 * x + (vt j).2.1 * y + (vt j).2.2 * z)
  apply sub_nonneg.mp
  refine signs (B := 127) (g := g) ?_ signT_eq ?_ ok ht (testBit_signT t ht) he
  · simp only [quickV, onesT_eq, tpx_eq, tpy_eq, tpz_eq, pack_eq_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold g
    ring
  · intro i hi
    obtain ⟨hx,hy,hz⟩ := vt_bound i hi
    rw [Nat.mul_add, Nat.mul_add] at hs
    refine lt_of_le_of_lt (Int.natAbs_sub_le _ _) (lt_of_le_of_lt ?_ hs)
    refine Nat.add_le_add_left ?_ _
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ((Int.natAbs_add_le _ _).trans ?_) ?_)
    all_goals simp only [Int.natAbs_mul]; gcongr

theorem blendS_eq {a c : ℕ} (ha : a < 90) (hc : c < 90) (k : ℕ) :
    blendS a c k = ((((8 - k : ℕ) : ℤ) * (vt a).1 + (k : ℤ) * (vt c).1) / 8,
      (((8 - k : ℕ) : ℤ) * (vt a).2.1 + (k : ℤ) * (vt c).2.1) / 8,
      (((8 - k : ℕ) : ℤ) * (vt a).2.2 + (k : ℤ) * (vt c).2.2) / 8) := by
  simp only [blendS, vS_eq a ha, vS_eq c hc]; rfl

theorem blend_real {x y : ℝ} {A C : ℤ} {k : ℕ} (hk : k ≤ 8) (ha : 8 ∣ A) (hc : 8 ∣ C)
    (hx : |x - (A : ℝ) / 2 ^ 80| ≤ 1 / 2 ^ 60) (hy : |y - (C : ℝ) / 2 ^ 80| ≤ 1 / 2 ^ 60) :
    |((1 - (k : ℝ) / 8) * x + (k : ℝ) / 8 * y) -
      (((((8 - k : ℕ) : ℤ) * A + (k : ℤ) * C) / 8 : ℤ) : ℝ) / 2 ^ 80| ≤ 1 / 2 ^ 60 := by
  have hd : (8 : ℤ) ∣ ((8 - k : ℕ) : ℤ) * A + (k : ℤ) * C :=
    dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hc _)
  rw [Int.cast_div hd (by norm_num)]
  push_cast [Nat.cast_sub hk]
  have hk' : (k : ℝ) ≤ 8 := by exact_mod_cast hk
  have h := (convex_Icc (-(1 / 2 ^ 60 : ℝ)) (1 / 2 ^ 60)) (abs_le.mp hx) (abs_le.mp hy)
    (a := 1 - (k : ℝ) / 8) (b := (k : ℝ) / 8) (by linarith) (by positivity) (by ring)
  rw [abs_le]
  simp only [Set.mem_Icc, smul_eq_mul] at h
  constructor <;> linarith

theorem blendS_err {a c k : ℕ} (ha : a < 90) (hc : c < 90) (hk : k ≤ 8) (i : Fin 3) :
    |(((1 - (k : ℝ) / 8) • vtx a + ((k : ℝ) / 8) • vtx c) - sR (blendS a c k)) i| ≤
      1 / 2 ^ 60 := by
  have ea := vR_err ha i
  have ec := vR_err hc i
  rw [blendS_eq ha hc]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vR, sR] at ea ec ⊢
  have hd (t : ℕ) : 8 ∣ (vt t).1 ∧ 8 ∣ (vt t).2.1 ∧ 8 ∣ (vt t).2.2 :=
    ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _⟩
  fin_cases i
  · exact blend_real hk (hd a).1 (hd c).1 ea ec
  · exact blend_real hk (hd a).2.1 (hd c).2.1 ea ec
  · exact blend_real hk (hd a).2.2 (hd c).2.2 ea ec

end Cayley

end
