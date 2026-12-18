module

public import Cayley.Soundness.Pack.Basic
public import Cayley.Checker.Leaf

@[expose] public section

/-!
# Packed vertex coordinates

Each 128-bit slot stores one signed coordinate translated by a common offset.
-/

namespace Cayley

open Cayley.Pack

set_option exponentiation.threshold 1024

open Cayley.Checker

/-- Vertex `t` of the kernel table. -/
def vt (t : ℕ) : ℤ × ℤ × ℤ := vertex t

theorem tpx_eq : (tpx : ℤ) = pack 128 (fun t => offT + (vt t).1) 90 := by decide +kernel
theorem tpy_eq : (tpy : ℤ) = pack 128 (fun t => offT + (vt t).2.1) 90 := by decide +kernel
theorem tpz_eq : (tpz : ℤ) = pack 128 (fun t => offT + (vt t).2.2) 90 := by decide +kernel
theorem onesT_eq : (onesT : ℤ) = pack 128 (fun _ => 1) 90 := by decide +kernel
theorem signT_eq : (signT : ℤ) = pack 128 (fun _ => 2^127) 90 := by decide +kernel

/-- The vertex coordinates are below `2^81` in absolute value. -/
theorem vt_bound : ∀ t < 90, (vt t).1.natAbs < 2 ^ 81 ∧ (vt t).2.1.natAbs < 2 ^ 81 ∧
    (vt t).2.2.natAbs < 2 ^ 81 := by decide +kernel

/-- The packed lookup returns the computed vertex at each valid index. -/
theorem vS_eq : ∀ s < 90, vS s = vt s := by decide +kernel

theorem testBit_signT : ∀ t < 90, signT.testBit (128*t+127) = true := by decide +kernel

end Cayley
end
