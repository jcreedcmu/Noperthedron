module

public import Cayley.Soundness.Leaf.GapPoly
public import Cayley.Soundness.Leaf.VertexTables
public import Cayley.Soundness.Pack.Bernstein

@[expose] public section

/-!
# Evaluation of gap polynomials, packed support scores and vertex interpolation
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

/-! ## The decoded polynomials -/

section polys

variable (b : Box) (S : ℤ × ℤ × ℤ)

theorem gapPE_fields_real (t : Fin 5 → ℝ) :
    let g := gapR b S t
    (gapPE b S).b0.ev t = g.b0 ∧ (gapPE b S).b1.ev t = g.b1 ∧ (gapPE b S).b2.ev t = g.b2 ∧
    (gapPE b S).kd.ev t = g.kd ∧ (gapPE b S).l0.ev t = g.l0 ∧
    (gapPE b S).l1.ev t = g.l1 ∧ (gapPE b S).l2.ev t = g.l2 :=
  ⟨gapPE_real b S t 0,
    gapPE_real b S t 1, gapPE_real b S t 2, gapPE_real b S t 3, gapPE_real b S t 4,
    gapPE_real b S t 5, gapPE_real b S t 6⟩

theorem gapPE_deg_le (hj : b.chart < 5) (hf : b.face < 6) (k : Fin 7) (i : Fin 5) :
    ((gapPE b S).get k).deg i ≤ 2 := by
  have h := congrFun (gapPE_deg b S k) i
  exact h ▸ gapDeg_le b hj hf _ k i

/-- The Kronecker point as a function. -/
abbrev pXv : Fin 5 → ℤ := fun i => pX i.val

theorem gapPE_fields_int :
    let g := pGapData b S
    (gapPE b S).b0.ev pXv = g.b0 ∧
    (gapPE b S).b1.ev pXv = g.b1 ∧ (gapPE b S).b2.ev pXv = g.b2 ∧
    (gapPE b S).kd.ev pXv = g.kd ∧ (gapPE b S).l0.ev pXv = g.l0 ∧
    (gapPE b S).l1.ev pXv = g.l1 ∧ (gapPE b S).l2.ev pXv = g.l2 :=
  ⟨gapPE_int b S 0,
    gapPE_int b S 1, gapPE_int b S 2, gapPE_int b S 3, gapPE_int b S 4,
    gapPE_int b S 5, gapPE_int b S 6⟩

theorem O_eq : O = 2 ^ 287 := by unfold O; norm_num [PW]

/-- The Bernstein transform and threshold subtraction fit in a signed slot. -/
theorem bern_room {n : ℕ} (h : n < 2 ^ 278) : 243 * (n : ℤ) + 2 ^ 278 ≤ O := by
  have hO : (O : ℤ) = 512 * 2 ^ 278 := by
    rw [O_eq]; push_cast
  have h' : (n : ℤ) < 2 ^ 278 := by exact_mod_cast h
  rw [hO]
  generalize (2 : ℤ) ^ 278 = Q at *
  omega

end polys

/-! ## Packed support comparisons -/

theorem testBit_top {x n : ℕ} (hx : x < 2 ^ (n + 1)) : x.testBit n = decide (2 ^ n ≤ x) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have h2 : x / 2 ^ n < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)]; rw [pow_succ] at hx; linarith
  by_cases h : 2 ^ n ≤ x
  · have : x / 2 ^ n = 1 := by
      have : 1 ≤ x / 2 ^ n := (Nat.le_div_iff_mul_le (Nat.two_pow_pos n)).2 (by rw [one_mul]; exact h)
      omega
    simp [this, h]
  · have : x / 2 ^ n = 0 := Nat.div_eq_of_lt (by omega)
    simp [this, h]

/-- One table term of the packed sum. -/
theorem tab_eq (e : ℤ) (tn tp : ℕ) (dn dp : ℕ → ℕ) (hn : tn = packN 320 dn 90)
    (hp : tp = packN 320 dp 90) :
    (if 0 ≤ e then tn else tp) * e.natAbs =
      packN 320 (fun t => e.natAbs * (if 0 ≤ e then dn t else dp t)) 90 := by
  rw [mul_comm]; split_ifs <;> simp only [hn, hp, packN_mul_left]

/-- Its slot `t`. -/
def quickDig (C e00 e01 e02 : ℤ) (t : ℕ) : ℕ :=
  C.toNat * 1 + e00.natAbs * (if 0 ≤ e00 then ((BT : ℤ) - (vt t).1).toNat else ((vt t).1 + BT).toNat) +
    (e01.natAbs * (if 0 ≤ e01 then ((BT : ℤ) - (vt t).2.1).toNat else ((vt t).2.1 + BT).toNat) +
      e02.natAbs * (if 0 ≤ e02 then ((BT : ℤ) - (vt t).2.2).toNat else ((vt t).2.2 + BT).toNat))

theorem quickV_eq (C e00 e01 e02 : ℤ) :
    quickV C e00 e01 e02 = packN 320 (quickDig C e00 e01 e02) 90 := by
  simp only [quickV, Nat.add_eq, Nat.mul_eq]
  rw [tab_eq e00 tnx tpx _ _ tnx_eq tpx_eq, tab_eq e01 tny tpy _ _ tny_eq tpy_eq,
    tab_eq e02 tnz tpz _ _ tnz_eq tpz_eq, onesT_eq]
  simp only [mul_comm _ C.toNat, packN_mul_left,
    ← packN_add]
  rfl

/-- The slot as an integer. -/
theorem quickDig_int (C e00 e01 e02 : ℤ) (hC : 0 ≤ C) {t : ℕ} (ht : t < 90) :
    (quickDig C e00 e01 e02 t : ℤ) = C + (BT : ℤ) * (e00.natAbs + e01.natAbs + e02.natAbs : ℕ) -
      ((vt t).1 * e00 + (vt t).2.1 * e01 + (vt t).2.2 * e02) := by
  obtain ⟨b1, b2, b3⟩ := vt_bound t ht
  have hB : (2 : ℕ) ^ 81 ≤ BT := by unfold BT; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have term : ∀ (e T : ℤ), T.natAbs < 2 ^ 81 →
      |e| * (if 0 ≤ e then ((((BT : ℤ) - T).toNat : ℕ) : ℤ) else (((T + BT).toNat : ℕ) : ℤ)) =
        (BT : ℤ) * |e| - T * e := by
    intro e T hT
    have hT' : |T| < (BT : ℤ) := by
      have : (T.natAbs : ℤ) < BT := by exact_mod_cast lt_of_lt_of_le hT hB
      rwa [Int.natCast_natAbs] at this
    have := abs_lt.1 hT'
    split_ifs with he
    · rw [Int.toNat_of_nonneg (by linarith), abs_of_nonneg he]; ring
    · rw [Int.toNat_of_nonneg (by linarith), abs_of_neg (by linarith)]; ring
  simp only [quickDig]
  push_cast
  rw [term e00 _ b1, term e01 _ b2, term e02 _ b3,
    Int.toNat_of_nonneg hC]
  ring

theorem quick_bit (q e00 e01 e02 : ℤ)
    (hC : 0 ≤ p2 319 + q - p2 90 * ((e00.natAbs : ℤ) + e01.natAbs + e02.natAbs))
    (hC2 : p2 319 + q - p2 90 * ((e00.natAbs : ℤ) + e01.natAbs + e02.natAbs) +
      2 * p2 90 * ((e00.natAbs : ℤ) + e01.natAbs + e02.natAbs) < p2 320)
    {t : ℕ} (ht : t < 90)
    (hb : (quickV (p2 319 + q - p2 90 * ((e00.natAbs : ℤ) + e01.natAbs + e02.natAbs)) e00 e01 e02).testBit
      (320 * t + 319) = true) :
    0 ≤ q - ((vt t).1 * e00 + (vt t).2.1 * e01 + (vt t).2.2 * e02) := by
  set C := p2 319 + q - p2 90 * ((e00.natAbs : ℤ) + e01.natAbs + e02.natAbs)
  have hBT : (p2 90 : ℤ) = BT := by simp [p2, BT]
  have hdig : ∀ j < 90, quickDig C e00 e01 e02 j < 2 ^ 320 := by
    intro j hj
    have e := quickDig_int C e00 e01 e02 hC hj
    obtain ⟨b1, b2, b3⟩ := vt_bound j hj
    have hB : (2 : ℕ) ^ 81 ≤ BT := by unfold BT; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
    have k : ∀ (e T : ℤ), T.natAbs < 2 ^ 81 → -(T * e) ≤ BT * e.natAbs := by
      intro e T hT
      have : (T.natAbs : ℤ) ≤ BT := by exact_mod_cast le_trans hT.le hB
      have h1 : -(T * e) ≤ |T * e| := neg_le_abs _
      rw [abs_mul] at h1
      have h2 : |T| * |e| ≤ BT * |e| := mul_le_mul_of_nonneg_right (by rwa [Int.natCast_natAbs] at this)
        (abs_nonneg _)
      simp only [Int.natCast_natAbs]; linarith
    have k1 := k e00 _ b1; have k2 := k e01 _ b2; have k3 := k e02 _ b3
    have hp : (p2 320 : ℤ) = ((2 ^ 320 : ℕ) : ℤ) := rfl
    rw [hBT] at hC2
    have : (quickDig C e00 e01 e02 j : ℤ) < ((2 ^ 320 : ℕ) : ℤ) := by
      rw [e, ← hp]
      push_cast at *
      linarith
    exact_mod_cast this
  rw [quickV_eq, testBit_packN hdig] at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨-, hb⟩ := hb
  have h1 : (320 * t + 319) / 320 = t := by omega
  have h2 : (320 * t + 319) % 320 = 319 := by omega
  rw [h1, h2, testBit_top (hdig t ht)] at hb
  simp only [decide_eq_true_eq] at hb
  have e := quickDig_int C e00 e01 e02 hC ht
  have hb' : ((2 ^ 319 : ℕ) : ℤ) ≤ (quickDig C e00 e01 e02 t : ℤ) := by exact_mod_cast hb
  rw [e, ← hBT] at hb'
  simp only [C, p2] at hb'
  push_cast at hb' ⊢
  linarith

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
