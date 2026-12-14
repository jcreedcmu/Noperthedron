module

public import Cayley.Soundness.Pack.Decode

@[expose] public section

/-!
# The quadratic layout

The 243 slots correspond to the exponent vectors in {0,1,2}⁵.
-/

namespace Cayley.Pack

set_option exponentiation.threshold 1024

open Cayley.Checker

/-- Radix 3 in every variable. -/
def L3 : Layout := ⟨fun _ => 3, ![1, 3, 9, 27, 81], 243⟩

def goodB (L : Layout) : Bool :=
  (List.range L.n).all (fun j => L.idx (L.dig j) == j) &&
  (List.range (L.r 0)).all fun a0 => (List.range (L.r 1)).all fun a1 =>
    (List.range (L.r 2)).all fun a2 => (List.range (L.r 3)).all fun a3 =>
      (List.range (L.r 4)).all fun a4 =>
        decide (L.idx ![a0, a1, a2, a3, a4] < L.n) &&
          (List.finRange 5).all fun i => L.dig (L.idx ![a0, a1, a2, a3, a4]) i == ![a0, a1, a2, a3, a4] i

theorem good_of (L : Layout) (h : goodB L = true) : L.Good := by
  simp only [goodB, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq, List.mem_finRange, true_implies] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun m hm => ?_⟩
  have hm' : m = ![m 0, m 1, m 2, m 3, m 4] := by
    funext i; fin_cases i <;> rfl
  rw [hm']
  exact h2 _ (hm 0) _ (hm 1) _ (hm 2) _ (hm 3) _ (hm 4)

theorem L3_good : L3.Good := good_of L3 (by decide +kernel)
theorem onesL3_eq : onesL3 = packN PW (fun _ => 1) L3.n := by decide +kernel
theorem pX_eq : (fun i : Fin 5 => pX i) = kron L3 := by
  funext i
  rw [pX, kron, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  fin_cases i <;> rfl

end Cayley.Pack

end
