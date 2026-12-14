module

public import Cayley.Soundness.Pack.Basic
public import Cayley.Checker.Leaf

@[expose] public section

/-!
# Packed vertex coordinates

Each 320-bit slot stores one signed coordinate translated by a common offset.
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

end Cayley

end
