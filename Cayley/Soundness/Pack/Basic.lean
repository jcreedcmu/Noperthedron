module

public import Mathlib.Algebra.BigOperators.ModEq
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Slot-packed natural numbers

`packN W d n = Σ_{j < n} d j · 2^(W j)`. When every digit is below `2^W`, each bit can be read
from the corresponding digit.
-/

namespace Cayley.Pack

/-- `Σ_{j < n} d j · 2^(W j)`. -/
def packN (W : ℕ) (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => packN W d n + d n * 2 ^ (W * n)

variable {W : ℕ} {d e : ℕ → ℕ} {n : ℕ}

theorem packN_succ (n : ℕ) : packN W d (n + 1) = packN W d n + d n * 2 ^ (W * n) := rfl

theorem packN_eq_sum : packN W d n = ∑ j ∈ Finset.range n, d j * 2 ^ (W * j) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [packN_succ, ih, Finset.sum_range_succ]

theorem packN_lt (hd : ∀ j < n, d j < 2 ^ W) : packN W d n < 2 ^ (W * n) := by
  induction n with
  | zero => simp [packN]
  | succ n ih =>
    rw [packN_succ, Nat.mul_succ, pow_add]
    have h1 := ih (fun j hj => hd j (by omega))
    have h2 : d n + 1 ≤ 2 ^ W := hd n (by omega)
    calc packN W d n + d n * 2 ^ (W * n) < 2 ^ (W * n) + d n * 2 ^ (W * n) := by omega
      _ = (d n + 1) * 2 ^ (W * n) := by ring
      _ ≤ 2 ^ W * 2 ^ (W * n) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (W * n) * 2 ^ W := by ring

theorem testBit_packN (hd : ∀ j < n, d j < 2 ^ W) (k : ℕ) :
    (packN W d n).testBit k = (decide (k < W * n) && (d (k / W)).testBit (k % W)) := by
  induction n with
  | zero => simp [packN]
  | succ n ih =>
    have ih' := ih (fun j hj => hd j (by omega))
    have hlt := packN_lt (W := W) (d := d) (n := n) (fun j hj => hd j (by omega))
    rw [packN_succ, add_comm, mul_comm, Nat.testBit_two_pow_mul_add _ hlt]
    by_cases hk : k < W * n
    · have hk' : k < W * (n + 1) := lt_of_lt_of_le hk (Nat.mul_le_mul_left _ (by omega))
      simp only [hk, ↓reduceIte, ih', decide_true, hk']
    · simp only [hk, ↓reduceIte]
      by_cases hk2 : k < W * (n + 1)
      · have hq : k / W = n := Nat.div_eq_of_lt_le (by rw [mul_comm]; omega)
          (by rw [mul_comm]; exact hk2)
        have hr : k % W = k - W * n := by
          have := Nat.div_add_mod k W; rw [hq] at this; omega
        rw [decide_eq_true hk2, hq, hr, Bool.true_and]
      · rw [decide_eq_false hk2, Bool.false_and]
        apply Nat.testBit_lt_two_pow
        calc d n < 2 ^ W := hd n (by omega)
          _ ≤ 2 ^ (k - W * n) := Nat.pow_le_pow_right (by norm_num) (by rw [Nat.mul_succ] at hk2; omega)

theorem packN_add : packN W (fun j => d j + e j) n = packN W d n + packN W e n := by
  simp only [packN_eq_sum, add_mul, Finset.sum_add_distrib]

theorem packN_mul_left (c : ℕ) : c * packN W d n = packN W (fun j => c * d j) n := by
  simp only [packN_eq_sum, Finset.mul_sum, mul_assoc]

end Cayley.Pack

end
