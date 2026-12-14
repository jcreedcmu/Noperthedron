module

public import Cayley.Soundness.Leaf.DomPoly
public import Cayley.Soundness.Leaf.GapSound

@[expose] public section

/-!
# Soundness of the kernel domain leaves
-/

namespace Cayley

open Cayley.Pack

set_option exponentiation.threshold 1024

open Cayley.Checker Matrix

/-! ## The chart test -/

/-- The chart-test expression. -/
def chartPE (b : Box) (k : ℕ) : PE := chartGen PE.add PE.sub PE.mul PE.c PE.x b k

theorem chartPE_int (b : Box) (k : ℕ) :
    (chartPE b k).ev pXv = chartGen Int.add Int.sub Int.mul (fun z => z) (fun i => pX i.val) b k :=
  chartGen_map PE.add PE.sub PE.mul PE.c PE.x Int.add Int.sub Int.mul (fun z => z)
    (fun i => pX i.val) (PE.ev pXv) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => by simp [PE.ev]) (fun _ => rfl) b k

theorem chartPE_real (b : Box) (k : ℕ) (t : Fin 5 → ℝ) :
    (chartPE b k).ev t = chartGen (· + ·) (· - ·) (· * ·) (fun z => (z : ℝ)) t b k :=
  chartGen_map PE.add PE.sub PE.mul PE.c PE.x (· + ·) (· - ·) (· * ·) (fun z => (z : ℝ)) t
    (PE.ev t) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) b k

theorem chartPE_nrm (b : Box) (k : ℕ) :
    (chartPE b k).nrm = chartGen Nat.add Nat.add Nat.mul Int.natAbs (fun _ => 1) b k :=
  chartGen_map PE.add PE.sub PE.mul PE.c PE.x Nat.add Nat.add Nat.mul Int.natAbs (fun _ => 1)
    PE.nrm (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) b k

theorem chartPE_fits (b : Box) (hj : b.chart < 5) (hf : b.face < 6) (k : ℕ) (hk : k < 5) :
    L3.Fits (chartPE b k) := by
  intro i
  have h := congrFun (chartGen_map PE.add PE.sub PE.mul PE.c PE.x dAdd dAdd dMul dC dX
    (fun e i => e.deg i) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => rfl) b k) i
  rw [chartGen_deg] at h
  have h2 := chart_deg_closed _ hj _ hf _ hk i
  rw [chartPE, h]
  show _ < 3
  omega
theorem entry_le_one {Z : Matrix (Fin 3) (Fin 3) ℝ} (hZ : Z ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (a c : Fin 3) : |Z a c| ≤ 1 := by
  have h := congrFun (congrFun (SO3_mul_transpose hZ) a) a
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply_eq] at h
  rw [abs_le]
  fin_cases c <;> simp <;> constructor <;> nlinarith [sq_nonneg (Z a 0), sq_nonneg (Z a 1),
    sq_nonneg (Z a 2)]

theorem trace_mul_approx {Z : Matrix (Fin 3) (Fin 3) ℝ} (hZ : Z ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {G G' : Matrix (Fin 3) (Fin 3) ℝ} {ε : ℝ} (hG : ∀ a c, |G a c - G' a c| ≤ ε) :
    |Matrix.trace (Z * G) - Matrix.trace (Z * G')| ≤ 9 * ε := by
  have hterm : ∀ a c, |Z a c * G c a - Z a c * G' c a| ≤ ε := by
    intro a c
    rw [← mul_sub, abs_mul]
    calc |Z a c| * |G c a - G' c a| ≤ 1 * ε :=
          mul_le_mul (entry_le_one hZ a c) (hG c a) (abs_nonneg _) (by norm_num)
      _ = ε := one_mul ε
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  have := hterm 0 0; have := hterm 0 1; have := hterm 0 2
  have := hterm 1 0; have := hterm 1 1; have := hterm 1 2
  have := hterm 2 0; have := hterm 2 1; have := hterm 2 2
  rw [abs_le] at *
  constructor <;> linarith

end Cayley

end
