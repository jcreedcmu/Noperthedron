module

public import Cayley.Soundness.Tables.Approx
public import Cayley.Checker.Tree
public import Mathlib.LinearAlgebra.CrossProduct

@[expose] public section

/-!
# Semantics of kernel boxes, and the geometric core of a gap leaf

A point of a kernel box `b` at normalized coordinates `t ∈ [-1,1]⁵` is
`X = (c + h t) / 2^K`. `gap_core` turns two families of real inequalities (one per outer
vertex, and the blown-up paired test) into `¬ RupPair`.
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

/-- The pose-validity facts the leaf proofs need about a box point. -/
structure PtOK (chart face : ℕ) (X : Fin 5 → ℝ) : Prop where
  disk : X 0 ^ 2 + X 1 ^ 2 ≤ 1
  rb : ∀ i, |rOf (kblow chart) face X i| ≤ 2
  blow : kblow chart = true → 0 ≤ X 4 ∧ X 4 ≤ 2 ∧ |X 2| ≤ 1 ∧ |X 3| ≤ 1

/-- A box point that would be a reduced Rupert pose. -/
def Bad (chart face : ℕ) (X : Fin 5 → ℝ) : Prop :=
  Reduced (X 0) (X 1) chart (rOf (kblow chart) face X) ∧
    RupPair (outerRot (X 0) (X 1)) (outerRot (X 0) (X 1) * Qm chart (rOf (kblow chart) face X))

/-- The outer numerator at a box point. -/
noncomputable def NoR (X : Fin 5 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  cayleyNumeratorMatrix (X 1) (-X 0) 0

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

theorem lin_smul (w0 w1 c : ℝ) (x : Fin 3 → ℝ) : lin w0 w1 (c • x) = c * lin w0 w1 x := by
  simp [lin]; ring

theorem lin_sub (w0 w1 : ℝ) (x y : Fin 3 → ℝ) : lin w0 w1 (x - y) = lin w0 w1 x - lin w0 w1 y := by
  simp [lin]; ring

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

theorem abs_lin_mulVec_le {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1) {e : Fin 3 → ℝ}
    {ε : ℝ} (he : ∀ i, |e i| ≤ ε) (w0 w1 : ℝ) :
    |lin w0 w1 (R *ᵥ e)| ≤ 2 * ε * (|w0| + |w1|) := by
  have h0 := abs_mulVec_le hR he 0
  have h1 := abs_mulVec_le hR he 1
  unfold lin
  calc |w0 * (R *ᵥ e) 0 + w1 * (R *ᵥ e) 1| ≤ |w0| * |(R *ᵥ e) 0| + |w1| * |(R *ᵥ e) 1| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ |w0| * (2 * ε) + |w1| * (2 * ε) := by gcongr
    _ = _ := by ring

theorem gap_identity (w0 w1 : ℝ) (Ro B C : Matrix (Fin 3) (Fin 3) ℝ) (Do κ Dr : ℝ)
    (y z : Fin 3 → ℝ) :
    lin w0 w1 ((Do • Ro) *ᵥ ((κ • B * (Dr • C)) *ᵥ y)) - κ * Dr * lin w0 w1 ((Do • Ro) *ᵥ z) =
      Do * κ * Dr * (lin w0 w1 ((Ro * (B * C)) *ᵥ y) - lin w0 w1 (Ro *ᵥ z)) := by
  simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, lin_smul]
  ring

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

theorem PtOK.outer_denom {chart face X} (h : PtOK chart face X) :
    1 ≤ cayleyDenom (X 1) (-X 0) 0 ∧ cayleyDenom (X 1) (-X 0) 0 ≤ 2 := by
  unfold cayleyDenom
  constructor <;> nlinarith [h.disk, sq_nonneg (X 0), sq_nonneg (X 1)]

theorem PtOK.relative_denom {chart face X} (h : PtOK chart face X) :
    let r := rOf (kblow chart) face X
    1 ≤ cayleyDenom (r 0) (r 1) (r 2) ∧ cayleyDenom (r 0) (r 1) (r 2) ≤ 13 := by
  intro r
  have hsq (i) : r i ^ 2 ≤ 2 ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.rb i) 2
  unfold cayleyDenom
  constructor
  · linarith [sq_nonneg (r 0), sq_nonneg (r 1), sq_nonneg (r 2)]
  · linarith [hsq 0, hsq 1, hsq 2]

/-! ## The geometric core of a gap leaf -/

/-- Both tests use the same allowance for errors in the tabulated coordinates. -/
noncomputable def gapMargin (chart : ℕ) (w0 w1 : ℝ) : ℝ :=
  128 * kapJ chart * (1 / 2 ^ 60) * (|w0| + |w1|)

/-- The ordinary support gap with the chart and Cayley denominators cleared. -/
noncomputable def scaledGap (chart face : ℕ) (X : Fin 5 → ℝ) (w0 w1 : ℝ) (S T : Fin 3 → ℝ) : ℝ :=
  let r := rOf (kblow chart) face X
  let R := outerRot (X 0) (X 1)
  cayleyDenom (X 1) (-X 0) 0 * kapJ chart * cayleyDenom (r 0) (r 1) (r 2) *
    (lin w0 w1 ((R * Qm chart r) *ᵥ S) - lin w0 w1 (R *ᵥ T))

/-- For a paired vertex the scaled gap is `ρ` times this quantity. -/
noncomputable def dividedGap (chart face : ℕ) (X : Fin 5 → ℝ) (w0 w1 : ℝ) (S : Fin 3 → ℝ) : ℝ :=
  let c := faceR face (X 2) (X 3)
  2 * lin w0 w1 (NoR X *ᵥ (chartMR chart *ᵥ dividedDisplacement c (X 4) S))

/-- One point of the inner hull suffices. Each outer vertex can be handled by
the ordinary gap, or by the divided gap when it coincides with the point at alignment. -/
theorem gap_core (chart face : ℕ) (hj : chart < 5) (X : Fin 5 → ℝ) (hpt : PtOK chart face X)
    (S : ℝ³) (hs : S ∈ exactHull) (w0 w1 : ℤ) (hw : w0 ≠ 0 ∨ w1 ≠ 0)
    (Ŝ : Fin 3 → ℝ) (hS : ∀ i, |(S.ofLp - Ŝ) i| ≤ 1 / 2 ^ 60)
    (Th : ℕ → Fin 3 → ℝ) (hT : ∀ tt < 90, ∀ i, |(vtx tt - Th tt) i| ≤ 1 / 2 ^ 60)
    (hv : ∀ tt < 90,
      gapMargin chart w0 w1 ≤ scaledGap chart face X w0 w1 Ŝ (Th tt) ∨
      (kblow chart = true ∧ vtx tt = chartB chart *ᵥ S.ofLp ∧
        gapMargin chart w0 w1 ≤ dividedGap chart face X w0 w1 Ŝ)) :
    ¬ RupPair (outerRot (X 0) (X 1)) (outerRot (X 0) (X 1) * Qm chart (rOf (kblow chart) face X)) := by
  simp only [gapMargin, scaledGap, dividedGap] at hv
  set r := rOf (kblow chart) face X
  set Ro := outerRot (X 0) (X 1)
  set Ri := Ro * Qm chart r
  set ε : ℝ := 1 / 2 ^ 60
  set κ := kapJ chart
  set Do := cayleyDenom (X 1) (-X 0) 0
  set Dr := cayleyDenom (r 0) (r 1) (r 2)
  set W := |(w0 : ℝ)| + |(w1 : ℝ)|
  have hε : 0 < ε := by positivity
  have hκ := kapJ_ge chart
  have hDo := hpt.outer_denom
  have hDr := hpt.relative_denom
  have hprod : 0 < Do * κ * Dr := by have := hDo.1; have := hDr.1; positivity
  have hRo : Roᵀ * Ro = 1 := SO3_transpose_mul (outerRot_mem_SO3 _ _)
  have hRiSO : Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ (outerRot_mem_SO3 _ _)
      (Submonoid.mul_mem _ (chartB_mem_SO3 _) (cayV_mem_SO3 _))
  have hRi : Riᵀ * Ri = 1 := SO3_transpose_mul hRiSO
  have hw' : (w0 : ℝ) ≠ 0 ∨ (w1 : ℝ) ≠ 0 := by exact_mod_cast hw
  apply not_rupPair_of_sep Ro Ri S hs w0 w1 hw'
  intro T
  obtain ⟨tt, htt, rfl⟩ := vIdx_surj T
  set Sv := S.ofLp
  change lin w0 w1 (Ro *ᵥ vtx tt) ≤ lin w0 w1 (Ri *ᵥ Sv)
  rcases hv tt htt with hgap | ⟨hbl, hσ, hL⟩
  · -- The two vertex errors cost at most 4εW before clearing denominators.
    have hi := abs_lin_mulVec_le (ε := ε) hRi hS w0 w1
    have ho := abs_lin_mulVec_le hRo (hT tt htt) w0 w1
    rw [Matrix.mulVec_sub, lin_sub] at hi ho
    have hmargin : Do * κ * Dr * (4 * ε * W) ≤ 128 * κ * ε * W := by
      calc
        _ ≤ 2 * κ * 13 * (4 * ε * W) := by
          have : 1 ≤ Dr := hDr.1
          gcongr <;> first | exact hDo.2 | exact hDr.2
        _ ≤ _ := by linarith [show 0 ≤ κ * ε * W by positivity]
    have h := le_of_mul_le_mul_left (hmargin.trans hgap) hprod
    unfold W at h
    linarith only [h, (abs_le.mp hi).1, (abs_le.mp ho).2]
  · -- At alignment the ordinary gap vanishes. Compare the divided gaps instead.
    obtain ⟨hρ0, hρ2, hs2, hs3⟩ := hpt.blow hbl
    set c := faceR face (X 2) (X 3)
    set ρ := X 4
    set M := chartMR chart
    set B := chartB chart
    have hc : ∀ i, |c i| ≤ 1 := faceR_bound _ _ _ hs2 hs3
    have hrc : r = ρ • c := by simp [r, rOf, hbl, c, ρ]
    have hM : M = κ • B := chartMR_eq _ hj
    have hNo : NoR X = Do • Ro := cayleyNumeratorMatrix_eq_denom_smul _ _ _
    set Lt := 2 * lin w0 w1 (NoR X *ᵥ (M *ᵥ dividedDisplacement c ρ Sv))
    set Lh := 2 * lin w0 w1 (NoR X *ᵥ (M *ᵥ dividedDisplacement c ρ Ŝ))
    have hRB : (Ro * B)ᵀ * (Ro * B) = 1 :=
      SO3_transpose_mul (Submonoid.mul_mem _ (outerRot_mem_SO3 _ _) (chartB_mem_SO3 _))
    have hdiff : |Lt - Lh| ≤ 80 * κ * ε * W := by
      set y := dividedDisplacement c ρ (Sv - Ŝ)
      have hy := dividedDisplacement_bound hc hρ0 hρ2 hS
      have hLd : Lt - Lh = 2 * (Do * κ) * lin w0 w1 ((Ro * B) *ᵥ y) := by
        rw [show y = _ from map_sub (dividedDisplacement c ρ) Sv Ŝ]
        simp only [Lt, Lh, hNo, hM, Matrix.smul_mulVec, Matrix.mulVec_smul,
          ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, lin_smul, lin_sub]
        ring
      rw [hLd, abs_mul, abs_mul]
      have hl := abs_lin_mulVec_le hRB hy w0 w1
      have hDoκ : |Do * κ| ≤ 2 * κ := by
        rw [abs_of_nonneg (by have := hDo.1; positivity)]; nlinarith [hDo.2]
      calc |(2 : ℝ)| * |Do * κ| * |lin w0 w1 ((Ro * B) *ᵥ y)|
          ≤ 2 * (2 * κ) * (2 * (10 * ε) * W) := by
            rw [abs_two]; gcongr
        _ = 80 * κ * ε * W := by ring
    have hid : Do * κ * Dr * (lin w0 w1 (Ri *ᵥ Sv) - lin w0 w1 (Ro *ᵥ (B *ᵥ Sv))) = ρ * Lt := by
      have h := congrArg (fun z => lin w0 w1 (NoR X *ᵥ (M *ᵥ z)))
        (cayV_displacement r c Sv ρ hrc)
      simp only [hNo, hM, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_sub,
        lin_smul, lin_sub] at h
      simp only [Ri, Qm, Lt, hNo, hM, Matrix.smul_mulVec, Matrix.mulVec_smul,
        ← Matrix.mulVec_mulVec, lin_smul]
      linear_combination h
    have hLt : 0 ≤ Lt := by
      have hpos : 0 ≤ κ * ε * W := by positivity
      linarith only [hpos, (abs_le.mp hdiff).1, hL]
    rw [hσ, ← sub_nonneg]
    apply nonneg_of_mul_nonneg_right _ hprod
    rw [hid]
    exact mul_nonneg hρ0 hLt

end Cayley

end
