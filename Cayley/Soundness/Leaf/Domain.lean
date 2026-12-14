module

public import Cayley.Soundness.Leaf.Orbit
public import Cayley.Soundness.Leaf.Gap

@[expose] public section

namespace Cayley.Projective
open Cayley.Pack Cayley.Checker Matrix
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option exponentiation.threshold 1024

noncomputable def orbitGroup (e g : ℕ) : M := if e = 0 then gHat g else turnGroup g

theorem orbitGroup_approx (e g : ℕ) (hg : g < 15) :
    ∀ i j, |gR g i j - orbitGroup e g i j| ≤ 1 / 2 ^ 60 := by
  unfold orbitGroup
  split
  · exact group_approx g hg
  · exact turnGroup_approx g hg

noncomputable def orbitY (b : Box) (e : ℕ) (t : Fin 5 → ℝ) : M :=
  if e = 0 then 1 else turn (view (kpt b t 0) (kpt b t 1))

noncomputable def orbitK (b : Box) (e : ℕ) (t : Fin 5 → ℝ) : ℝ :=
  let r := rOf (kblow b.chart) b.face (kpt b t)
  kapJ 4 * kapJ b.chart * (if e = 0 then 2^80 else 2^60) * (betaSc b * cayleyDenom (r 0) (r 1) (r 2)) *
    (if e = 0 then 1 else (128 * ((2:ℝ)^b.K)^2)^2 * normSq (kpt b t 0) (kpt b t 1))

theorem orbit_scaled (b : Box) (hb : Inv b) {e g a : ℕ} (he : e < 2)
    (ha : a = 0 ∨ a = 4) (h : orbit b e g a = true) {t : Fin 5 → ℝ}
    (ht : ∀ i, |t i| ≤ 1) :
    let Q := Qm b.chart (rOf (kblow b.chart) b.face (kpt b t))
    let F := trace ((chartB a)ᵀ * (orbitY b e t * Q) * orbitGroup e g) - (if a = 4 then 1 / 8 else 0)
    (orbitError b e : ℝ) < orbitK b e t * (F - trace Q) ∧
    (orbitError b e : ℝ) < orbitK b e t * (F - (trace (tauRᵀ * Q) - 1 / 8)) := by
  intro Q F
  obtain ⟨h1,h2⟩ := orbit_bounds b hb he ha h ht
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · obtain ⟨e1,e2⟩ := orbR0 b hb.chart g a ha t
    simp only [orbitGen,ite_true] at h1 h2
    simp only [F,orbitK,orbitY,orbitGroup,ite_true,mul_one,one_mul]
    exact ⟨h1.trans_eq e1,h2.trans_eq e2⟩
  · obtain ⟨e1,e2⟩ := orbitR1 b hb.chart g a ha t
    simp only [F,Q,orbitK,orbitY,orbitGroup,one_ne_zero,ite_false]
    rw [e1] at h1
    rw [e2] at h2
    exact ⟨h1,h2⟩

/-- The table error in one trace is at most nine times the entrywise error. -/
theorem orbit_margin {b : Box} (e : ℕ) {t : Fin 5 → ℝ}
    (hp : PointOK b.chart b.face (kpt b t)) :
    0 < orbitK b e t ∧ 9 * (1/2^60) * orbitK b e t ≤ (orbitError b e : ℝ) := by
  let r := rOf (kblow b.chart) b.face (kpt b t)
  let D := cayleyDenom (r 0) (r 1) (r 2)
  let U := (2:ℝ)^b.K
  let d := normSq (kpt b t 0) (kpt b t 1)
  have hd : 0 < d := normSq_pos _ _
  have hd3 : d ≤ 3 := normSq_le hp.u hp.v
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one hp.denom.1
  have hD13 : D ≤ 13 := hp.denom.2
  have hκ := kapJ_ge 4
  have hκ' := kapJ_ge b.chart
  have hB : 0 < betaSc b := by unfold betaSc; split <;> positivity
  have hk4 : (kappaTau : ℝ) = kapJ 4 := rfl
  have hkj : (chartKI b.chart : ℝ) = kapJ b.chart := rfl
  have hU : (p2 (14+4*b.K) : ℝ) = (128 * U^2)^2 := by
    rw [p2_cast,pow_add,mul_comm 4 b.K,pow_mul]
    unfold U
    ring
  let A := kapJ 4 * kapJ b.chart * betaSc b
  have ha : 0 < A := by unfold A; positivity
  have hu : 0 < U := by unfold U; positivity
  constructor
  · change 0 < kapJ 4 * kapJ b.chart * (if e = 0 then 2^80 else 2^60) * (betaSc b * D) *
      (if e = 0 then 1 else (128 * U^2)^2 * d)
    split_ifs <;> positivity
  · have h9 : 9 * D * (if e = 0 then (1:ℝ) else d) ≤ 1024 := by
      split
      · linarith
      · nlinarith
    have h := mul_le_mul_of_nonneg_left h9
      (show 0 ≤ A * (if e = 0 then 2^20 else (128*U^2)^2) by split <;> positivity)
    unfold A D d r at h
    simp only [orbitK,orbitError,Int.cast_mul,Int.cast_ofNat,hk4,hkj,numSc_real,
      apply_ite (Int.cast : ℤ → ℝ),hU,p2_cast]
    unfold U at *
    split_ifs at h ⊢ <;> linear_combination h

theorem orbit_sound (b : Box) (hb : Inv b) {e g a : ℕ} (he : e < 2)
    (hg : g < 15) (ha : a = 0 ∨ a = 4) (h : orbit b e g a = true) {t : Fin 5 → ℝ}
    (ht : ∀ i, |t i| ≤ 1) (hpt : PointOK b.chart b.face (kpt b t)) :
    Fsc (Qm b.chart (rOf (kblow b.chart) b.face (kpt b t))) <
      Fsc (orbitY b e t * Qm b.chart (rOf (kblow b.chart) b.face (kpt b t)) * gR g) := by
  obtain ⟨h0, h4⟩ := orbit_scaled b hb he ha h ht
  set r := rOf (kblow b.chart) b.face (kpt b t)
  set Q := Qm b.chart r
  set K := orbitK b e t
  set ε : ℝ := 1 / 2 ^ 60
  obtain ⟨hK,hErr⟩ := orbit_margin e hpt
  -- the true score of the orbit element is within `9ε` of the checked one
  set Y := orbitY b e t
  have hYQ : (chartB a)ᵀ * (Y * Q) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    have hBt := SO3_transpose_mem (chartB_mem_SO3 a)
    have hY : Y ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      simp only [Y, orbitY]; split_ifs
      · exact Submonoid.one_mem _
      · exact hpt.admissible.rotation
    exact Submonoid.mul_mem _ hBt (Submonoid.mul_mem _ hY
      (Submonoid.mul_mem _ (chartB_mem_SO3 _) (cayV_mem_SO3 _)))
  have happ := trace_mul_approx hYQ (G := gR g) (G' := orbitGroup e g)
    (orbitGroup_approx e g hg)
  set Ft := trace ((chartB a)ᵀ * (Y * Q) * gR g) - (if a = 4 then 1 / 8 else 0)
  set F' := trace ((chartB a)ᵀ * (Y * Q) * orbitGroup e g) - (if a = 4 then 1 / 8 else 0)
  have hFF : F' - 9 * ε ≤ Ft := by
    simp only [Ft, F']; linarith [(abs_le.1 happ).1]
  have beats (score : ℝ) (hscore : (orbitError b e : ℝ) < K * (F' - score)) : score < Ft := by
    have h : K * (9 * ε) < K * (F' - score) := by rw [mul_comm K]; exact hErr.trans_lt hscore
    linarith only [lt_of_mul_lt_mul_left h hK.le, hFF]
  have hFsc : Ft ≤ Fsc (Y * Q * gR g) := by
    simp only [Ft, Fsc]
    rcases ha with rfl | rfl
    · simp only [chartB_zero_eq, transpose_one, Matrix.one_mul, show ((0 : ℕ) = 4) = False by decide,
        ↓reduceIte, sub_zero, Matrix.mul_assoc]
      exact le_max_left _ _
    · simp only [ite_true, Matrix.mul_assoc]
      exact le_max_right _ _
  exact lt_of_lt_of_le (max_lt (beats _ h0) (beats _ h4)) hFsc

theorem domain_sound : DomainSound := by
  intro b hb c ok X hx hp
  obtain ⟨t,ht,rfl⟩ := Box.exists_kpt hx
  obtain ⟨hch,_,horb⟩ := hp.admissible
  simp only [domain,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at ok
  obtain ⟨⟨hc,hc'⟩,ok⟩ := ok
  split at ok
  · exact (chart_sound b hb.chart hb.face (k := c-2) (by omega) ok ht).not_ge (hch _ (by omega))
  · let e := (c-7)/30
    have ha : (if (c-7)%2 == 0 then 0 else 4 : ℕ) = 0 ∨ (if (c-7)%2 == 0 then 0 else 4 : ℕ) = 4 := by split <;> simp
    have he : (c-7)/30 < 2 := by omega
    have hg : (c-7)/2%15 < 15 := Nat.mod_lt _ (by decide)
    have h := orbit_sound b hb he hg ha ok ht hp
    apply h.not_ge
    simpa only [orbitY,decide_eq_true_eq,ite_not] using horb (decide (e ≠ 0)) ((c-7)/2%15)

end Cayley.Projective

end
