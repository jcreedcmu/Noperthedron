module

public import Cayley.Soundness.Leaf.OrbitBounds

@[expose] public section

namespace Cayley.Projective
open Cayley.Pack Cayley.Checker Matrix
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

open Real

theorem round60_err {x : ℝ} {z : ℤ} (h : |x - (z : ℝ) / 2^80| ≤ 1 / 2^71) :
    |x - (round60 z : ℝ) / 2^60| ≤ 1 / 2^60 := by
  have hr : |z - 2^20 * round60 z| ≤ (2:ℤ)^19 := by
    rw [abs_le]
    norm_num [round60,p2]
    omega
  have h' : |(z : ℝ) - 2^20 * (round60 z : ℝ)| ≤ (2:ℝ)^19 := by exact_mod_cast hr
  rw [abs_le] at h h' ⊢
  constructor <;> linarith

noncomputable def turnGroup (g : ℕ) : M :=
  let x := (round60 (cosM g) : ℝ) / 2^60
  let y := (round60 (sinM g) : ℝ) / 2^60
  !![x, -y, 0; y, x, 0; 0, 0, 1]

theorem turnGroup_approx (g : ℕ) (hg : g < 15) (i k : Fin 3) :
    |gR g i k - turnGroup g i k| ≤ 1 / 2^60 := by
  have hc := round60_err (cos_tab_err g hg)
  have hs := round60_err (sin_tab_err g hg)
  fin_cases i <;> fin_cases k <;> simp [gR, Rz_mat, turnGroup]
  all_goals rw [abs_le] at hc hs ⊢; constructor <;> linarith

theorem imat_turnC (g a : ℕ) :
    imat (turnC g a) = chartMR a * ((2 : ℝ) ^ 60 • (turnGroup g)ᵀ) := by
  rw [turnC, imat_mmI, imat_chartMI]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [imat,turnGroup,cosM,sinM,p2_cast] <;> field_simp

noncomputable def normSq (u v : ℝ) := view u v ⬝ᵥ view u v

theorem normSq_pos (u v : ℝ) : 0 < normSq u v := by
  simp [normSq, view, dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (u - 1/2),sq_nonneg (57/128*u*v)]

theorem normSq_le {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    normSq u v ≤ 3 := by
  obtain ⟨hu0,hu1⟩ := hu
  obtain ⟨hv0,hv1⟩ := hv
  have h : 57/128 * u * v ≤ 1 := by
    calc
      _ ≤ (1:ℝ) * 1 * 1 := by gcongr; norm_num
      _ = _ := by norm_num
  simp [normSq, view, dotProduct, Fin.sum_univ_three]
  nlinarith [show 0 ≤ 57/128*u*v by positivity]

/-- Clearing the denominator of the half-turn needs only one squared norm. -/
theorem turnGen_real (u v U : ℝ) :
    let T := turnGen (· + ·) (· - ·) (· * ·) (fun z => (z : ℝ)) (U*u) (U*v) U
    let d := (128 * U^2)^2 * normSq u v
    nmat T = d • turn (view u v) ∧ T.d = d := by
  intro T d
  have he (i j : Fin 3) : (d • turn (view u v)) i j =
      (128 * U^2)^2 * (2 * view u v i * view u v j - normSq u v * (1 : M) i j) := by
    change d * ((2 * view u v i * view u v j - normSq u v * (1 : M) i j) / normSq u v) = _
    unfold d
    rw [mul_assoc, mul_div_cancel₀ _ (normSq_pos u v).ne']
  constructor
  · ext i j
    rw [he]
    fin_cases i <;> fin_cases j <;>
      simp [T,turnGen,nmat,normSq,view,dotProduct,Fin.sum_univ_three] <;> ring
  · simp [T,d,turnGen,normSq,view,dotProduct,Fin.sum_univ_three]
    ring

theorem orbitR1 (b : Box) (hj : b.chart < 5) (g : ℕ) (a : ℕ) (ha : a = 0 ∨ a = 4)
    (t : Fin 5 → ℝ) :
    let r := rOf (kblow b.chart) b.face (kpt b t)
    let Q := Qm b.chart r
    let Do := normSq (kpt b t 0) (kpt b t 1)
    let K := kapJ 4 * kapJ b.chart * 2 ^ 60 * (betaSc b * cayleyDenom (r 0) (r 1) (r 2)) *
      ((128 * ((2 : ℝ) ^ b.K)^2)^2 * Do)
    let F := trace ((chartB a)ᵀ * (turn (view (kpt b t 0) (kpt b t 1)) * Q) * turnGroup g) -
      (if a = 4 then 1 / 8 else 0)
    (orbitGen (· + ·) (· - ·) (· * ·) (fun z => (z : ℝ)) t b 1 g a).1 = K * (F - trace Q) ∧
      (orbitGen (· + ·) (· - ·) (· * ·) (fun z => (z : ℝ)) t b 1 g a).2 =
        K * (F - (trace (tauRᵀ * Q) - 1 / 8)) := by
  intro r Q Do K F
  obtain ⟨hN, hD⟩ := numR_eq b t
  simp only [numR] at hN hD
  change nmat _ = betaSc b • cayleyNumeratorMatrix (r 0) (r 1) (r 2) at hN
  change _ = betaSc b * cayleyDenom (r 0) (r 1) (r 2) at hD
  have hC : cayleyNumeratorMatrix (r 0) (r 1) (r 2) = cayleyDenom (r 0) (r 1) (r 2) • cayV r :=
    cayleyNumeratorMatrix_eq_denom_smul _ _ _
  have hM := chartMR_eq b.chart hj
  have h0 := chartMR_eq 0 (by norm_num)
  have h4 := chartMR_eq 4 (by norm_num)
  have hk4 : ((kappaTau : ℤ) : ℝ) = kapJ 4 := rfl
  have hB4 : chartB 4 = tauR := rfl
  have hu := kpt_num b t 0 0 rfl
  have hv := kpt_num b t 1 1 rfl
  -- the pieces
  set U : ℝ := 2 ^ b.K with hU
  set Hm := turn (view (kpt b t 0) (kpt b t 1)) with hHm
  set βD := betaSc b * cayleyDenom (r 0) (r 1) (r 2)
  have hNm : nmat (numGen (· + ·) (· - ·) (· * ·) (fun z => (z : ℝ)) t b) = βD • cayV r := by
    rw [hN, hC, smul_smul]
  have hW : ∀ k : ℕ, k < 5 → chartMR k * ((2 : ℝ) ^ 60 • (turnGroup g)ᵀ) *
      (chartMR b.chart * nmat (numGen (· + ·) (· - ·) (· * ·) (fun z => (z : ℝ)) t b))ᵀ =
      (kapJ k * kapJ b.chart * 2 ^ 60 * βD) • (chartB k * (turnGroup g)ᵀ * Qᵀ) := by
    intro k hk
    rw [chartMR_eq k hk, hM, hNm]
    simp only [Q, Qm, transpose_smul, transpose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1; ring
  have htr : ∀ k : ℕ, k < 5 → trace (((chartMR b.chart)ᵀ * chartMR k)ᵀ *
      nmat (numGen (· + ·) (· - ·) (· * ·) (fun z => (z : ℝ)) t b)) =
      kapJ k * kapJ b.chart * βD * trace ((chartB k)ᵀ * Q) := by
    intro k hk
    rw [chartMR_eq k hk, hM, hNm]
    simp only [Q, Qm, transpose_smul, transpose_mul, transpose_transpose, Matrix.smul_mul, Matrix.mul_smul,
      trace_smul, smul_eq_mul, Matrix.mul_assoc]
    ring
  have key : ∀ (Ba : Matrix (Fin 3) (Fin 3) ℝ),
      trace (Hmᵀ * (Ba * (turnGroup g)ᵀ * Qᵀ)) = trace (Baᵀ * (Hm * Q) * turnGroup g) := by
    intro Ba
    rw [← trace_transpose]
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  obtain ⟨hHc,hdo⟩ := turnGen_real (kpt b t 0) (kpt b t 1) U
  -- the code as traces
  simp only [orbitGen, one_ne_zero, ↓reduceIte, trR, frob_real, nmat_m3, nmat_m3t, imat_mtm,
    imat_chartMI, imat_turnC g a, p2_cast, hu, hv, hdo, hHc, hD, ← hU, ← hHm]
  rcases ha with rfl | rfl
  · rw [hW 0 (by norm_num), htr 0 (by norm_num), htr 4 (by norm_num)]
    simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, key]
    simp only [F, K, chartB_zero_eq, kapJ_zero, show ((0 : ℕ) = 4) = False by decide, ↓reduceIte,
      transpose_one, Matrix.one_mul]
    push_cast [hk4]
    have hkj : ((chartKI b.chart : ℤ) : ℝ) = kapJ b.chart := rfl
    simp only [p2_cast, hB4, hkj, U, βD, Hm, Do]
    constructor <;> ring
  · rw [hW 4 (by norm_num), htr 0 (by norm_num), htr 4 (by norm_num)]
    simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, key]
    simp only [F, K, chartB_zero_eq, kapJ_zero, hB4, ite_true, transpose_one,
      Matrix.one_mul]
    push_cast [hk4, p2_cast]
    have hkj : ((chartKI b.chart : ℤ) : ℝ) = kapJ b.chart := rfl
    simp only [hkj, U, βD, Hm, Do]
    constructor <;> ring

end Cayley.Projective

end
