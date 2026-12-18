module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reading signs from packed integers

Both the support and the corner tests add the same bias to each signed
coefficient. After biasing, the high bit records nonnegativity.
-/

namespace Cayley.Pack

/-- Low slot first, so the recursive step drops exactly one digit. -/
def pack (W : ℕ) (g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => 2^W * pack W (fun i => g (i+1)) n + g 0

theorem pack_eq_sum (W : ℕ) (g : ℕ → ℤ) (n : ℕ) :
    pack W g n = ∑ i ∈ Finset.range n, g i * 2^(W*i) := by
  induction n generalizing g with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, ih, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.mul_succ, pow_add, mul_zero, pow_zero, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The bound ensures that biased digits neither borrow nor carry.
Only the high bit of the requested digit needs to be read. -/
theorem sign_of_bit {n i B : ℕ} {g : ℕ → ℤ} (hi : i < n)
    (hg : ∀ j < n, (g j).natAbs < 2^B)
    (ok : (pack (B+1) (fun j => g j + 2^B) n).toNat.testBit ((B+1)*i+B) = true) :
    0 ≤ g i := by
  have cast : (2:ℤ)^B = ↑((2:ℕ)^B) := by simp
  induction n generalizing i g with
  | zero => omega
  | succ n ih =>
    have pos (j) (hj : j < n+1) : 0 ≤ g j + 2^B := by
      rw [cast]
      have := hg j hj
      omega
    let rest := pack (B+1) (fun j => g (j+1) + 2^B) n
    have hr : 0 ≤ rest := by
      unfold rest
      rw [pack_eq_sum]
      exact Finset.sum_nonneg fun j hj => mul_nonneg
        (pos _ (Nat.succ_lt_succ (Finset.mem_range.mp hj))) (by positivity)
    have h0 := hg 0 (by omega)
    have hd : (g 0 + 2^B).toNat < 2^(B+1) := by rw [cast, pow_succ]; omega
    rw [pack, Int.toNat_add (mul_nonneg (by positivity) hr) (pos _ (by omega)),
      Int.toNat_mul (by positivity) hr, Int.toNat_pow_of_nonneg (by decide : (0:ℤ) ≤ 2)] at ok
    change (2^(B+1) * rest.toNat + (g 0 + 2^B).toNat).testBit _ = true at ok
    rw [Nat.testBit_two_pow_mul_add _ hd] at ok
    cases i with
    | zero =>
      simp only [mul_zero, zero_add, Nat.lt_succ_self, ↓reduceIte] at ok
      by_contra hn
      rw [Nat.testBit_lt_two_pow (by rw [cast]; omega)] at ok
      contradiction
    | succ i =>
      rw [Nat.mul_succ, ite_eq_right (by omega), show (B+1)*i+(B+1)+B-(B+1) = (B+1)*i+B by omega] at ok
      exact ih (g := fun j => g (j+1)) (by omega : i < n)
        (fun j hj => hg _ (by omega)) ok

/-- Masking the high bits checks all slots at once. A mask of exceptions
can omit particular slots from the comparison. -/
theorem signs {B n i mask exempt : ℕ} {g : ℕ → ℤ} {z : ℤ}
    (hz : z = ∑ j ∈ Finset.range n, g j * 2^((B+1)*j))
    (hm : (mask : ℤ) = pack (B+1) (fun _ => 2^B) n)
    (hg : ∀ j < n, (g j).natAbs < 2^B)
    (ok : ((z + mask).toNat &&& mask) ||| exempt = mask)
    (hi : i < n) (bit : mask.testBit ((B+1)*i+B) = true)
    (skip : exempt.testBit ((B+1)*i+B) = false) : 0 ≤ g i := by
  apply sign_of_bit hi hg
  have h := congrArg (fun v : ℕ => v.testBit ((B+1)*i+B)) ok
  simp only [Nat.testBit_lor, Nat.testBit_land, bit, skip, Bool.and_true, Bool.or_false] at h
  rw [hz, hm, pack_eq_sum, ← Finset.sum_add_distrib] at h
  simpa only [pack_eq_sum, add_mul] using h

end Cayley.Pack
end
