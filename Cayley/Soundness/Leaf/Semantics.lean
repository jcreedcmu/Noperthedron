module

public import Cayley.Soundness.Tables.Approx
public import Cayley.Checker.Tree
public import Mathlib.LinearAlgebra.CrossProduct

@[expose] public section

/-!
# Dyadic boxes and relative rotations

The normalized coordinates t in [-1,1]⁵ give the point (c + h t) / 2^K.
Near a contact, factor the radial coordinate out of the displacement.
-/

namespace Cayley

open Noperthedron Real
open scoped Matrix

/-- After clearing denominators, the displacement under `Cay(ρ c)` is
`2ρ` times this linear map, including at `ρ = 0`. -/
noncomputable def dividedDisplacement (c : Fin 3 → ℝ) (ρ : ℝ) :
    (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  crossProduct c + ρ • (crossProduct c).comp (crossProduct c)

theorem dividedDisplacement_apply (c : Fin 3 → ℝ) (ρ : ℝ) (S : Fin 3 → ℝ) :
    dividedDisplacement c ρ S = c ⨯₃ S + ρ • (c ⨯₃ (c ⨯₃ S)) := rfl

/-- The blow-up direction on cube face `face`. -/
def faceR (face : ℕ) (s0 s1 : ℝ) : Fin 3 → ℝ :=
  let sg : ℝ := if face % 2 = 0 then 1 else -1
  match face / 2 with
  | 0 => ![sg, s0, s1]
  | 1 => ![s1, sg, s0]
  | _ => ![s0, s1, sg]

/-- Charts 0 and 4 are blown up. -/
def kblow (chart : ℕ) : Bool := chart = 0 || chart = 4

/-- The Cayley vector of a box point. -/
def rOf (blowup : Bool) (face : ℕ) (X : Fin 5 → ℝ) : Fin 3 → ℝ :=
  if blowup then X 4 • faceR face (X 2) (X 3) else ![X 2, X 3, X 4]

/-- The real point of a kernel box at normalized coordinates `t`. -/
noncomputable def kpt (b : Checker.Box) (t : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  ((b.c.getD i 0 : ℝ) + (b.h.getD i 0 : ℝ) * t i) / 2 ^ b.K

/-- The real points of a kernel box: `|2^K Xᵢ − cᵢ| ≤ hᵢ` in every coordinate. -/
def _root_.Cayley.Checker.Box.pts (b : Checker.Box) : Set (Fin 5 → ℝ) :=
  {X | ∀ i : Fin 5, |2 ^ b.K * X i - (b.c.getD i 0 : ℝ)| ≤ (b.h.getD i 0 : ℝ)}

/-- Every point of a box has normalized coordinates in `[-1,1]⁵`. -/
theorem _root_.Cayley.Checker.Box.exists_kpt {b : Checker.Box} {X : Fin 5 → ℝ} (hX : X ∈ b.pts) :
    ∃ t : Fin 5 → ℝ, (∀ i, |t i| ≤ 1) ∧ kpt b t = X := by
  refine ⟨fun i => (2 ^ b.K * X i - (b.c.getD i 0 : ℝ)) / (b.h.getD i 0 : ℝ), fun i => ?_,
    funext fun i => ?_⟩
  · have h := hX i
    rcases eq_or_lt_of_le ((abs_nonneg _).trans h) with h0 | hpos
    · simp only [← h0, div_zero, abs_zero, zero_le_one]
    · rw [abs_div, abs_of_pos hpos, div_le_one hpos]; exact h
  · have h := hX i
    have hU : (2 : ℝ) ^ b.K ≠ 0 := by positivity
    simp only [kpt]
    rcases eq_or_lt_of_le ((abs_nonneg _).trans h) with h0 | hpos
    · rw [← h0] at h
      have := abs_nonpos_iff.mp h
      rw [← h0, zero_mul, add_zero, div_eq_iff hU]
      linarith
    · field_simp
      ring

/-- The chart weights `κⱼ` and the integer chart matrices `Mⱼ = κⱼ Bⱼ`, as reals. -/
noncomputable def kapJ (j : ℕ) : ℝ := (Checker.chartKI j : ℝ)

noncomputable def chartMR (j : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let (m00, m01, m02, m10, m11, m12, m20, m21, m22) := Checker.chartMI j
  !![(m00 : ℝ), m01, m02; m10, m11, m12; m20, m21, m22]

theorem chartMR_eq (j : ℕ) (hj : j < 5) : chartMR j = kapJ j • chartB j := by
  have hk : kapR ≠ 0 := by unfold kapR c3xR c3yR; norm_num
  interval_cases j
  all_goals (ext a b; fin_cases a <;> fin_cases b <;>
    simp [chartMR, kapJ, Checker.chartMI, Checker.chartKI, chartB, tauR, kappaTau, c3x, c3y, kapR, c3xR, c3yR] <;>
    field_simp)
  all_goals norm_num

theorem kapJ_ge (j : ℕ) : 1 ≤ kapJ j := by
  unfold kapJ Checker.chartKI
  split
  · simp [kappaTau, c3x, c3y]
  · simp

/-! ## Real-number facts -/

/-- An orthogonal matrix moves each coordinate of an `ε`-small vector by at most `2ε`. -/
theorem abs_mulVec_le {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1) {e : Fin 3 → ℝ} {ε : ℝ}
    (he : ∀ i, |e i| ≤ ε) (i : Fin 3) : |(R *ᵥ e) i| ≤ 2 * ε := by
  have hε : 0 ≤ ε := le_trans (abs_nonneg _) (he 0)
  have hnorm : (R *ᵥ e) ⬝ᵥ (R *ᵥ e) = e ⬝ᵥ e := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_transpose, hR,
      Matrix.transpose_one, Matrix.one_mulVec]
  have hsq : ∀ j, e j ^ 2 ≤ ε ^ 2 := fun j => by
    have := he j; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hsum : (R *ᵥ e) i ^ 2 ≤ 3 * ε ^ 2 := by
    have h0 := hsq 0; have h1 := hsq 1; have h2 := hsq 2
    simp only [dotProduct, Fin.sum_univ_three] at hnorm
    fin_cases i <;> simp <;> nlinarith [sq_nonneg ((R *ᵥ e) 0), sq_nonneg ((R *ᵥ e) 1),
      sq_nonneg ((R *ᵥ e) 2)]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ((R *ᵥ e) i - 2 * ε), sq_nonneg ((R *ᵥ e) i + 2 * ε)]

theorem num_sub_denom (r S : Fin 3 → ℝ) :
    cayleyNumeratorMatrix (r 0) (r 1) (r 2) *ᵥ S - cayleyDenom (r 0) (r 1) (r 2) • S =
      (2 : ℝ) • (r ⨯₃ S + r ⨯₃ (r ⨯₃ S)) := by
  ext i; fin_cases i <;>
    simp [cayleyNumeratorMatrix, cayleyDenom, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

theorem cayV_displacement (r c S : Fin 3 → ℝ) (ρ : ℝ) (hr : r = ρ • c) :
    let D := cayleyDenom (r 0) (r 1) (r 2)
    (D • cayV r) *ᵥ S - D • S = (2 * ρ) • dividedDisplacement c ρ S := by
  intro D
  have hC : cayleyNumeratorMatrix (r 0) (r 1) (r 2) = D • cayV r :=
    cayleyNumeratorMatrix_eq_denom_smul _ _ _
  rw [← hC, num_sub_denom, hr, dividedDisplacement_apply, mul_smul]
  simp only [map_smul, LinearMap.smul_apply, smul_add]

theorem faceR_bound (face : ℕ) (s0 s1 : ℝ) (h0 : |s0| ≤ 1) (h1 : |s1| ≤ 1) :
    ∀ i, |faceR face s0 s1 i| ≤ 1 := by
  intro i
  simp only [faceR]
  generalize face / 2 = m
  have hsg : |(if face % 2 = 0 then (1 : ℝ) else -1)| ≤ 1 := by split_ifs <;> simp
  rcases m with _ | _ | m <;> fin_cases i <;> simpa using ‹_›

theorem cross_bound {c e : Fin 3 → ℝ} {δ : ℝ} (hc : ∀ i, |c i| ≤ 1) (he : ∀ i, |e i| ≤ δ) :
    ∀ i, |(c ⨯₃ e) i| ≤ 2 * δ := by
  have hp : ∀ a b, |c a * e b| ≤ δ := fun a b => by
    rw [abs_mul]
    calc |c a| * |e b| ≤ 1 * δ := mul_le_mul (hc a) (he b) (abs_nonneg _) (by norm_num)
      _ = δ := one_mul δ
  intro i
  fin_cases i <;> simp only [cross_apply] <;>
    · simp
      calc _ ≤ _ := abs_sub _ _
        _ ≤ δ + δ := add_le_add (hp _ _) (hp _ _)
        _ = 2 * δ := by ring

theorem dividedDisplacement_bound {c e : Fin 3 → ℝ} {ρ ε : ℝ}
    (hc : ∀ i, |c i| ≤ 1) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 2) (he : ∀ i, |e i| ≤ ε) (i : Fin 3) :
    |dividedDisplacement c ρ e i| ≤ 10 * ε := by
  have h1 := cross_bound hc he
  have h2 := cross_bound hc h1
  rw [dividedDisplacement_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hρ]
  calc
    _ ≤ 2 * ε + 2 * (2 * (2 * ε)) := by gcongr <;> first | exact h1 i | exact h2 i
    _ = 10 * ε := by ring

theorem pairOf_eq {chart s t : ℕ} (hs : s < 90) (h : pairOf chart s = some t) :
    vtx t = chartB chart *ᵥ vtx s := by
  unfold pairOf at h
  split_ifs at h with h0 h4
  · cases h
    rw [h0]
    ext i; fin_cases i <;> simp [chartB, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rw [h4]; exact tau_pair s t hs h

end Cayley

end
