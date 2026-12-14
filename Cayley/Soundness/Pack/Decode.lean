module

public import Cayley.Soundness.Pack.Layout
public import Cayley.Checker.Leaf
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

/-!
# Offsets, sign bits and the Kronecker evaluation point
-/

namespace Cayley.Pack

set_option exponentiation.threshold 1024

open Cayley.Checker

/-! ## Masks on packed numbers -/

variable {W : ℕ} {n : ℕ}

theorem land_mask {d m : ℕ → ℕ} (hd : ∀ j < n, d j < 2 ^ W) (hm : ∀ j < n, m j ≤ 1) :
    packN W d n &&& packN W (fun j => (2 ^ W - 1) * m j) n = packN W (fun j => m j * d j) n := by
  have hmask : ∀ j < n, (2 ^ W - 1) * m j < 2 ^ W := fun j hj => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hm j hj) with h | h <;> rw [h] <;> simp
  rw [packN_land hd hmask]
  refine packN_congr fun j hj => ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hm j hj) with h | h <;> rw [h]
  · simp
  · simp only [mul_one, one_mul]
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hd j hj)]

/-! ## The decode -/

/-! The checker writes `Nat.land a b` etc.; these are the notations. -/
theorem nat_land (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem nat_shiftRight (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
theorem nat_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem nat_add (a b : ℕ) : Nat.add a b = a + b := rfl
theorem nat_sub (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem pM_eq : pM = 2 ^ PW - 1 := by delta pM; rfl
theorem PW_pos : 0 < PW := by decide

/-- The offset `2^(PW-1)`. -/
def O : ℕ := 2 ^ (PW - 1)

theorem O_lt : O < 2 ^ PW := Nat.pow_lt_pow_right (by norm_num) (by decide)
theorem O_pos : 0 < O := Nat.two_pow_pos _

/-- Numbers of the form `2^(PW-1) + c` with `|c| < 2^(PW-1)`. -/
theorem digit_lt {c : ℤ} (hc : |c| < (O : ℤ)) : (c + O).toNat < 2 ^ PW := by
  have h : ((2 ^ PW : ℕ) : ℤ) = 2 * (O : ℤ) := by
    rw [O]; push_cast; rw [← pow_succ']; rfl
  have := (abs_lt.1 hc).2
  have h2 : (0 : ℤ) < O := by exact_mod_cast O_pos
  omega

/-- Offset digits. -/
def odig (c : ℕ → ℤ) (j : ℕ) : ℕ := (c j + O).toNat

theorem odig_lt {c : ℕ → ℤ} {n : ℕ} (hc : ∀ j < n, |c j| < O) : ∀ j < n, odig c j < 2 ^ PW :=
  fun j hj => digit_lt (hc j hj)

/-- The sign of an offset digit. -/
theorem odig_div {c : ℤ} (hc : |c| < O) :
    (c + O).toNat / O = if 0 ≤ c then 1 else 0 := by
  have hO : (0 : ℤ) < O := by exact_mod_cast O_pos
  have h1 := (abs_lt.1 hc).1
  have h2 := (abs_lt.1 hc).2
  split_ifs with h
  · apply Nat.div_eq_of_lt_le
    · omega
    · have : ((2 * O : ℕ) : ℤ) = 2 * (O : ℤ) := by push_cast; ring
      omega
  · apply Nat.div_eq_of_lt_le <;> omega

/-- The Kronecker point of a layout. -/
def kron (L : Layout) (i : Fin 3) : ℤ := 2 ^ (PW * L.s i)

end Cayley.Pack

end
