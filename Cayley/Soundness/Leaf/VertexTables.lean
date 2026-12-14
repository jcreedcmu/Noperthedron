module

public import Cayley.Soundness.Pack.Basic
public import Cayley.Checker.Leaf

@[expose] public section

/-!
# The vertex-packed tables of the gap checker

The tables `tpx … taz` hold one 320-bit slot per outer vertex. `vtxSplit` visits exactly the
vertices whose slot sign bit is set.
-/

namespace Cayley

open Cayley.Pack

set_option exponentiation.threshold 1024

open Cayley.Checker

/-- Vertex `t` of the kernel table. -/
def vt (t : ℕ) : ℤ × ℤ × ℤ := vertex t

/-- The slot offset of the tables. -/
def BT : ℕ := 2 ^ 90

theorem tpx_eq : tpx = packN 320 (fun t => ((vt t).1 + BT).toNat) 90 := by decide +kernel
theorem tpy_eq : tpy = packN 320 (fun t => ((vt t).2.1 + BT).toNat) 90 := by decide +kernel
theorem tpz_eq : tpz = packN 320 (fun t => ((vt t).2.2 + BT).toNat) 90 := by decide +kernel
theorem tnx_eq : tnx = packN 320 (fun t => ((BT : ℤ) - (vt t).1).toNat) 90 := by decide +kernel
theorem tny_eq : tny = packN 320 (fun t => ((BT : ℤ) - (vt t).2.1).toNat) 90 := by decide +kernel
theorem tnz_eq : tnz = packN 320 (fun t => ((BT : ℤ) - (vt t).2.2).toNat) 90 := by decide +kernel
theorem tax_eq : tax = packN 320 (fun t => BT - (vt t).1.natAbs) 90 := by decide +kernel
theorem tay_eq : tay = packN 320 (fun t => BT - (vt t).2.1.natAbs) 90 := by decide +kernel
theorem taz_eq : taz = packN 320 (fun t => BT - (vt t).2.2.natAbs) 90 := by decide +kernel
theorem onesT_eq : onesT = packN 320 (fun _ => 1) 90 := by decide +kernel

/-- The vertex coordinates are below `2^81` in absolute value. -/
theorem vt_bound : ∀ t < 90, (vt t).1.natAbs < 2 ^ 81 ∧ (vt t).2.1.natAbs < 2 ^ 81 ∧
    (vt t).2.2.natAbs < 2 ^ 81 := by decide +kernel

/-- The packed lookup returns the computed vertex at each valid index. -/
theorem vS_eq : ∀ s < 90, vS s = vt s := by decide +kernel

theorem testBit_signT {t : ℕ} (ht : t < 90) : signT.testBit (320 * t + 319) = true := by
  have h1 : ∀ j < 90, (fun _ => 1) j < 2 ^ 320 := fun _ _ => Nat.one_lt_two_pow (by norm_num)
  change (onesT <<< 319).testBit _ = true
  rw [Nat.testBit_shiftLeft, onesT_eq, testBit_packN h1]
  have h2 : 320 * t + 319 - 319 = 320 * t := by omega
  simp [h2, Nat.mul_mod_right]
  omega

/-- A vertex either passes the packed test or its fail bit is set. -/
theorem testBit_fails (V : ℕ) {t : ℕ} (ht : t < 90) :
    (Nat.xor signT (Nat.land V signT)).testBit (320 * t + 319) = !V.testBit (320 * t + 319) := by
  change (signT ^^^ (V &&& signT)).testBit _ = _
  rw [Nat.testBit_xor, Nat.testBit_land, testBit_signT ht]
  cases V.testBit (320 * t + 319) <;> rfl

/-- `vtxSplit` visits every vertex whose bit is set. -/
theorem vtxSplit_sound (f : ℕ → Bool) :
    ∀ (depth lo n m : ℕ), vtxSplit f depth lo n m = true → ∀ i < n,
      m.testBit (320 * i + 319) = true →
      f (lo + i) = true := by
  intro depth
  induction depth with
  | zero =>
    intro lo n m h i _ hb
    simp only [vtxSplit, beq_iff_eq] at h
    subst h; simp at hb
  | succ d ih =>
    intro lo n m h i hi hb
    simp only [vtxSplit] at h
    by_cases hm : m = 0
    · subst hm; simp at hb
    · simp only [beq_iff_eq, hm, ↓reduceIte] at h
      by_cases hn : n ≤ 1
      · simp only [hn, ↓reduceIte] at h
        have hi0 : i = 0 := by omega
        subst hi0
        simpa using h
      · simp only [hn, ↓reduceIte, Bool.and_eq_true] at h
        obtain ⟨hl, hr⟩ := h
        by_cases hih : i < n / 2
        · apply ih lo (n / 2) _ hl i hih
          change (m &&& (2 ^ (320 * (n / 2)) - 1)).testBit _ = true
          rw [Nat.testBit_land, Nat.testBit_two_pow_sub_one, hb]
          simp only [Bool.true_and, decide_eq_true_eq]
          have : 320 * (i + 1) ≤ 320 * (n / 2) := Nat.mul_le_mul_left _ hih
          omega
        · have h1 := ih (lo + n / 2) (n - n / 2) _ hr (i - n / 2) (by omega) (by
            change (m >>> (320 * (n / 2))).testBit _ = true
            rw [Nat.testBit_shiftRight]
            have : 320 * (n / 2) + (320 * (i - n / 2) + 319) = 320 * i + 319 := by
              have : n / 2 ≤ i := by omega
              rw [Nat.mul_sub]; omega
            rw [this]; exact hb)
          have h2 : lo + n / 2 + (i - n / 2) = lo + i := by omega
          rwa [h2] at h1

end Cayley

end
