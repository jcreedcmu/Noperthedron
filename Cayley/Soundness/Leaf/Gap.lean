module

public import Cayley.Soundness.Leaf.Scores

@[expose] public section

namespace Cayley.Projective
open Cayley.Checker Noperthedron Matrix
open scoped Matrix

theorem squash_bound {f : ℕ} {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    ∀ i, |squash (faceR f x y) i| ≤ 1 := by
  have h := faceR_bound f x y hx hy
  intro i
  fin_cases i <;> simp [squash,h,abs_div]; linarith [h 2]

theorem PointOK.denom {j f X} (hp : PointOK j f X) :
    let r := rOf f X
    1 ≤ cayleyDenom (r 0) (r 1) (r 2) ∧ cayleyDenom (r 0) (r 1) (r 2) ≤ 13 := by
  intro r
  have hr (i) : |r i| ≤ 2 := by
    obtain ⟨h0,h4⟩ := hp.radial
    simp only [r,rOf,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg h0]
    exact (mul_le_of_le_one_right h0 (squash_bound hp.first hp.second i)).trans (by linarith)
  have hsq (i) : r i ^ 2 ≤ 2 ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hr i) 2
  unfold cayleyDenom
  constructor
  · linarith [sq_nonneg (r 0), sq_nonneg (r 1), sq_nonneg (r 2)]
  · linarith [hsq 0, hsq 1, hsq 2]

/-- The ordinary test covers both the error on the rotated point and that on an outer vertex. -/
theorem ordinary {b : Box} {a : Normal} {S : ℤ × ℤ × ℤ} {t : Fin 5 → ℝ}
    (hp : PointOK b.chart b.face (kpt b t)) {x : V} (he : ∀ l, |(x - sR S) l| ≤ 1/2^60)
    (bound : let r := rOf b.face (kpt b t)
      128*(a.err:ℝ) ≤ cayleyDenom (r 0) (r 1) (r 2) *
        (units a (Qm b.chart r *ᵥ sR S) - a.score)) :
    let r := rOf b.face (kpt b t)
    a.score + (a.err:ℝ) ≤ units a (Qm b.chart r *ᵥ x) := by
  intro r
  have hd := hp.denom
  let D := cayleyDenom (r 0) (r 1) (r 2)
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one hd.1
  have hm : 3 * (a.err:ℝ) ≤ units a (Qm b.chart r *ᵥ sR S) - a.score := by
    apply le_of_mul_le_mul_left _ hD
    have h13 : D ≤ 13 := hd.2
    change 128*(a.err:ℝ) ≤ D * (units a (Qm b.chart r *ᵥ sR S) - a.score) at bound
    linarith only [bound,mul_le_mul_of_nonneg_right h13 (err_nonneg a),err_nonneg a]
  have ho : (Qm b.chart r)ᵀ * Qm b.chart r = 1 :=
    SO3_transpose_mul (Submonoid.mul_mem _ (chartB_mem_SO3 _) (cayV_mem_SO3 _))
  have hdiff := err_bound a (abs_mulVec_le ho he)
  rw [mulVec_sub,units_sub] at hdiff
  linarith only [hm, (abs_le.mp hdiff).1]

/-- The rounding error in a contact displacement scales with the radius.
Keep this factor throughout, including when the radius vanishes. -/
theorem paired {b : Box}
    {a : Normal} {S : ℤ × ℤ × ℤ} {t : Fin 5 → ℝ}
    (hp : PointOK b.chart b.face (kpt b t)) {x : V} (he : ∀ l, |(x - sR S) l| ≤ 1/2^60)
    (bound : let r := rOf b.face (kpt b t)
      2*kpt b t 4*(128*(a.err:ℝ)) ≤ cayleyDenom (r 0) (r 1) (r 2) *
        (units a (Qm b.chart r *ᵥ sR S) - units a (chartB b.chart *ᵥ sR S))) :
    let r := rOf b.face (kpt b t)
    units a (chartB b.chart *ᵥ x) ≤ units a (Qm b.chart r *ᵥ x) := by
  intro r
  let c := squash (faceR b.face (kpt b t 2) (kpt b t 3))
  let ρ := kpt b t 4
  let B := chartB b.chart
  let L := dividedDisplacement c ρ
  obtain ⟨h0,h2⟩ := hp.radial
  have hc : ∀ i, |c i| ≤ 1 := squash_bound hp.first hp.second
  have hl := dividedDisplacement_bound hc h0 (by linarith) he
  have hdiff := err_bound a (m := 20) (e := B *ᵥ L (x - sR S)) (fun i => by
    refine (abs_mulVec_le (SO3_transpose_mul (chartB_mem_SO3 b.chart)) hl i).trans ?_
    norm_num)
  rw [map_sub,mulVec_sub,units_sub] at hdiff
  let D := cayleyDenom (r 0) (r 1) (r 2)
  have hd : 0 < D := lt_of_lt_of_le zero_lt_one hp.denom.1
  have ident (z : V) : D * (units a (Qm b.chart r *ᵥ z) - units a (B *ᵥ z)) =
      2*ρ*units a (B *ᵥ L z) := by
    have hid := congrArg (fun v => units a (B *ᵥ v)) (cayV_displacement r c z ρ rfl)
    simp only [Qm, ← mulVec_mulVec, smul_mulVec, mulVec_sub, mulVec_smul, units, weight_smul,
      weight_sub, D,B,L] at hid ⊢
    linear_combination hid
  change 2*ρ*(128*(a.err:ℝ)) ≤ D * (units a (Qm b.chart r *ᵥ sR S) -
    units a (B *ᵥ sR S)) at bound
  rw [ident] at bound
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hd
  rw [ident]
  have aux : -(128*(a.err:ℝ)) ≤ units a (B *ᵥ L x) - units a (B *ᵥ L (sR S)) := by
    linarith only [(abs_le.mp hdiff).1,err_nonneg a]
  linarith only [bound, mul_le_mul_of_nonneg_left aux (show 0 ≤ 2*ρ by
    exact mul_nonneg (by norm_num) h0)]

set_option maxRecDepth 4096 in
theorem support_sound : SupportSound := by
  intro b hb i j k hi hj hk a pos ok X hx hp
  obtain ⟨t,ht,rfl⟩ := Box.exists_kpt hx
  intro y
  have bound := gap_bound _ _ _ hb ok ht
  simp only [checkNormal,Bool.and_eq_true] at ok
  have matchTop := ok.1.1.2
  obtain ⟨htop,hpos,hmax⟩ := scores ok.1.2
  have he := point_err hi hj hk
  have hv (l) (hl : l < 90) : |units a (vtx l) - units a (vR l)| ≤ a.err := by
    simpa only [units_sub,one_mul] using
      err_bound a (m := 1) (e := vtx l - vR l) (by simpa only [one_mul] using vR_err hl)
  have hu : 0 < units a y ∧ ∀ l < 90, units a (vtx l) ≤ units a y := by
    cases h : contact b i k with
    | none =>
      simp only [h,Option.isSome_none,Bool.false_eq_true,ite_false,one_mul] at bound hmax
      have hy := ordinary hp he bound
      change (a.score:ℝ) + a.err ≤ units a y at hy
      refine ⟨by linarith only [hy,hpos,err_nonneg a], fun l hl => ?_⟩
      linarith only [hy,(abs_le.mp (hv l hl)).2,hmax l hl (by simp)]
    | some l =>
      simp only [h,Option.isSome_some,ite_true] at bound hmax
      simp [h] at matchTop
      subst l
      obtain ⟨hk0,hpair⟩ : k = 0 ∧
          pairOf b.chart i = some a.top := by
        unfold contact at h
        split_ifs at h
        simp_all only [Bool.and_eq_true,decide_eq_true_eq]
        tauto
      have hy := paired hp he bound
      have hi' : (innerPt i j k).ofLp = vtx i := by simp [innerPt,hk0,vtx]
      change units a (chartB b.chart *ᵥ (innerPt i j k).ofLp) ≤ units a y at hy
      rw [hi', ← pairOf_eq hi hpair] at hy
      have low := (abs_le.mp (hv _ htop)).1
      rw [score_top _ htop] at low
      refine ⟨by linarith only [low,hpos,hy], fun l hl => ?_⟩
      by_cases eq : l = a.top
      · rw [eq]; exact hy
      linarith only [low,hy,(abs_le.mp (hv l hl)).2,hmax l hl (fun _ => eq)]
  change 0 < weight a y ∧ ∀ T : VertexIndex, weight a (exactVertex T).ofLp ≤ weight a y
  refine ⟨pos_of_mul_pos_right (show (0:ℝ) < 2^80 * weight a y from hu.1) (by positivity), ?_⟩
  intro T
  obtain ⟨l,hl,rfl⟩ := vIdx_surj T
  exact le_of_mul_le_mul_left (hu.2 l hl) (by positivity : (0:ℝ) < 2^80)

end Cayley.Projective

end
