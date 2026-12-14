module

public import Cayley.Soundness.Pack.Sound
public import Cayley.Soundness.Leaf.Semantics

@[expose] public section

/-!
# The gap-leaf polynomials

`gapGen` is generic in the arithmetic, so its integer instance (the checker) and its `PE`
instance (polynomial expressions) are related by evaluation, and so is its real instance.
-/

namespace Cayley

open Cayley.Pack

open Cayley.Checker

section map

variable {R S : Type} (addR subR mulR : R → R → R) (cR : ℤ → R) (xR : Fin 5 → R)
  (addS subS mulS : S → S → S) (cS : ℤ → S) (xS : Fin 5 → S) (f : R → S)
  (hadd : ∀ a b, f (addR a b) = addS (f a) (f b)) (hsub : ∀ a b, f (subR a b) = subS (f a) (f b))
  (hmul : ∀ a b, f (mulR a b) = mulS (f a) (f b)) (hc : ∀ z, f (cR z) = cS z)
  (hx : ∀ i, f (xR i) = xS i)
include hadd hsub hmul hc

theorem gChart_map (chart : ℕ) (y0 y1 y2 : R) :
    (f (gChart subR mulR cR addR chart y0 y1 y2).1, f (gChart subR mulR cR addR chart y0 y1 y2).2.1,
      f (gChart subR mulR cR addR chart y0 y1 y2).2.2) =
      gChart subS mulS cS addS chart (f y0) (f y1) (f y2) := by
  unfold gChart
  split <;> simp [hadd, hsub, hmul, hc]

omit hadd hsub hmul hc in
theorem gFace_map (face : ℕ) (a b c : R) :
    f (gFace face a b c).1 = (gFace face (f a) (f b) (f c)).1 ∧
      f (gFace face a b c).2.1 = (gFace face (f a) (f b) (f c)).2.1 ∧
      f (gFace face a b c).2.2 = (gFace face (f a) (f b) (f c)).2.2 := by
  unfold gFace; split_ifs <;> simp

include hx in
theorem gapCore_map (chart face : ℕ) (U : R) (cc hh : ℕ → R) (sx sy sz : R) :
    let g := gapCore addR subR mulR cR xR chart face U cc hh sx sy sz
    let g' := gapCore addS subS mulS cS xS chart face (f U) (fun i => f (cc i)) (fun i => f (hh i))
      (f sx) (f sy) (f sz)
    f g.b0 = g'.b0 ∧ f g.b1 = g'.b1 ∧
      f g.b2 = g'.b2 ∧ f g.kd = g'.kd ∧ f g.l0 = g'.l0 ∧ f g.l1 = g'.l1 ∧ f g.l2 = g'.l2 := by
  intro g g'
  have hgc := gChart_map addR subR mulR cR addS subS mulS cS f hadd hsub hmul hc
  have h1 : ∀ ch y0 y1 y2, f (gChart subR mulR cR addR ch y0 y1 y2).1 =
      (gChart subS mulS cS addS ch (f y0) (f y1) (f y2)).1 := fun ch y0 y1 y2 => by
    rw [← hgc]
  have h2 : ∀ ch y0 y1 y2, f (gChart subR mulR cR addR ch y0 y1 y2).2.1 =
      (gChart subS mulS cS addS ch (f y0) (f y1) (f y2)).2.1 := fun ch y0 y1 y2 => by
    rw [← hgc]
  have h3 : ∀ ch y0 y1 y2, f (gChart subR mulR cR addR ch y0 y1 y2).2.2 =
      (gChart subS mulS cS addS ch (f y0) (f y1) (f y2)).2.2 := fun ch y0 y1 y2 => by
    rw [← hgc]
  have hf1 := fun face a b c => (gFace_map f face a b c).1
  have hf2 := fun face a b c => (gFace_map f face a b c).2.1
  have hf3 := fun face a b c => (gFace_map f face a b c).2.2
  simp only [g, g', gapCore]
  split_ifs <;> simp only [h1, h2, h3, hf1, hf2, hf3, hadd, hsub, hmul, hc, hx, and_self]

end map

/-! ## The real instance -/

open Matrix

/-- The gap-leaf data at a real point `t`. -/
noncomputable def gapR (b : Box) (S : ℤ × ℤ × ℤ) (t : Fin 5 → ℝ) : GData ℝ :=
  gapGen (· + ·) (· - ·) (· * ·) (fun z => (z : ℝ)) t b S

theorem p2_cast (k : ℕ) : ((p2 k : ℤ) : ℝ) = 2 ^ k := by simp [p2]

theorem gChart_real1 (chart : ℕ) (hj : chart < 5) (y0 y1 y2 : ℝ) :
    (gChart (· - ·) (· * ·) (fun z : ℤ => (z : ℝ)) (· + ·) chart y0 y1 y2).1 =
      ∑ j : Fin 3, chartMR chart 0 j * ![y0, y1, y2] j := by
  interval_cases chart <;> simp [gChart, chartMR, Checker.chartMI, Fin.sum_univ_three]

theorem gChart_real2 (chart : ℕ) (hj : chart < 5) (y0 y1 y2 : ℝ) :
    (gChart (· - ·) (· * ·) (fun z : ℤ => (z : ℝ)) (· + ·) chart y0 y1 y2).2.1 =
      ∑ j : Fin 3, chartMR chart 1 j * ![y0, y1, y2] j := by
  interval_cases chart <;> simp [gChart, chartMR, Checker.chartMI, Fin.sum_univ_three]

theorem gChart_real3 (chart : ℕ) (hj : chart < 5) (y0 y1 y2 : ℝ) :
    (gChart (· - ·) (· * ·) (fun z : ℤ => (z : ℝ)) (· + ·) chart y0 y1 y2).2.2 =
      ∑ j : Fin 3, chartMR chart 2 j * ![y0, y1, y2] j := by
  interval_cases chart <;> simp [gChart, chartMR, Checker.chartMI, Fin.sum_univ_three]

/-- The scale of `β`: `U⁴` (blown up) or `U²`. -/
noncomputable def betaSc (b : Box) : ℝ :=
  if b.chart = 0 ∨ b.chart = 4 then ((2 : ℝ) ^ b.K) ^ 4 else ((2 : ℝ) ^ b.K) ^ 2

/-- The dyadic numerator of a box coordinate. -/
theorem kpt_num (b : Box) (t : Fin 5 → ℝ) (i : Fin 5) (j : ℕ) (h : i.val = j) :
    ((b.c.getD j 0 : ℤ) : ℝ) + ((b.h.getD j 0 : ℤ) : ℝ) * t i = 2 ^ b.K * kpt b t i := by
  subst j
  unfold kpt
  field_simp

theorem gFace_real (face : ℕ) (U x2 x3 : ℝ) :
    (gFace face (if face % 2 = 0 then U else ((0 : ℤ) : ℝ) - U) (U * x2) (U * x3)).1 =
        U * faceR face x2 x3 0 ∧
      (gFace face (if face % 2 = 0 then U else ((0 : ℤ) : ℝ) - U) (U * x2) (U * x3)).2.1 =
        U * faceR face x2 x3 1 ∧
      (gFace face (if face % 2 = 0 then U else ((0 : ℤ) : ℝ) - U) (U * x2) (U * x3)).2.2 =
        U * faceR face x2 x3 2 := by
  have hsg : (if face % 2 = 0 then U else ((0 : ℤ) : ℝ) - U) =
      U * (if face % 2 = 0 then 1 else -1) := by split_ifs <;> simp
  rw [hsg]
  simp only [gFace, faceR]
  by_cases h0 : face / 2 = 0
  · simp [h0]
  · by_cases h1 : face / 2 = 1
    · simp [h1]
    · obtain ⟨k, hk⟩ : ∃ k, face / 2 = k + 2 := ⟨face / 2 - 2, by omega⟩
      simp [hk]

theorem gapR_beta (b : Box) (hj : b.chart < 5) (S : ℤ × ℤ × ℤ) (t : Fin 5 → ℝ) :
    let g := gapR b S t
    let r := rOf (kblow b.chart) b.face (kpt b t)
    let v := chartMR b.chart *ᵥ (cayleyNumeratorMatrix (r 0) (r 1) (r 2) *ᵥ svec S)
    g.b0 = betaSc b * v 0 ∧ g.b1 = betaSc b * v 1 ∧ g.b2 = betaSc b * v 2 ∧
      g.kd = kapJ b.chart * betaSc b * cayleyDenom (r 0) (r 1) (r 2) := by
  intro g r v
  have hF := gFace_real b.face (2 ^ b.K) (kpt b t 2) (kpt b t 3)
  simp only [g, gapR, gapGen, gapCore, v, r, p2_cast,
    kpt_num b t 2 2 rfl, kpt_num b t 3 3 rfl, kpt_num b t 4 4 rfl]
  by_cases hbl : b.chart = 0 ∨ b.chart = 4
  · have hk : kblow b.chart = true := by simp [kblow]; exact hbl
    simp only [hbl, ↓reduceIte, hF.1, hF.2.1, hF.2.2, gChart_real1 _ hj, gChart_real2 _ hj,
      gChart_real3 _ hj, betaSc, rOf, hk, svec, kapJ]
    generalize faceR b.face (kpt b t 2) (kpt b t 3) = fv
    generalize kpt b t 4 = ρ
    generalize (2 : ℝ) ^ b.K = U
    simp only [mulVec, dotProduct, Fin.sum_univ_three, cayleyNumeratorMatrix, cayleyDenom,
      Pi.smul_apply, smul_eq_mul, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two,
      empty_val', cons_val_fin_one, vecHead, vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      Fin.isValue]
    refine ⟨by ring, by ring, by ring, by ring⟩
  · have hk : kblow b.chart = false := by simp [kblow]; tauto
    simp only [hbl, ↓reduceIte, gChart_real1 _ hj, gChart_real2 _ hj,
      gChart_real3 _ hj, betaSc, rOf, hk, svec, kapJ]
    generalize kpt b t 2 = x2
    generalize kpt b t 3 = x3
    generalize kpt b t 4 = x4
    generalize (2 : ℝ) ^ b.K = U
    simp only [mulVec, dotProduct, Fin.sum_univ_three, cayleyNumeratorMatrix, cayleyDenom,
      of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two,
      empty_val', cons_val_fin_one, vecHead, vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      Fin.isValue, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by ring, by ring, by ring, by ring⟩

theorem gapR_L (b : Box) (hj : b.chart < 5) (hbl : b.chart = 0 ∨ b.chart = 4) (S : ℤ × ℤ × ℤ)
    (t : Fin 5 → ℝ) :
    let g := gapR b S t
    let c := faceR b.face (kpt b t 2) (kpt b t 3)
    let v := chartMR b.chart *ᵥ dividedDisplacement c (kpt b t 4) (svec S)
    g.l0 = ((2 : ℝ) ^ b.K) ^ 3 * v 0 ∧ g.l1 = ((2 : ℝ) ^ b.K) ^ 3 * v 1 ∧
      g.l2 = ((2 : ℝ) ^ b.K) ^ 3 * v 2 := by
  intro g c v
  have hF := gFace_real b.face (2 ^ b.K) (kpt b t 2) (kpt b t 3)
  simp only [g, gapR, gapGen, gapCore, v, c, p2_cast,
    kpt_num b t 2 2 rfl, kpt_num b t 3 3 rfl, kpt_num b t 4 4 rfl, hbl, ↓reduceIte, hF.1, hF.2.1,
    hF.2.2, gChart_real1 _ hj, gChart_real2 _ hj, gChart_real3 _ hj, svec]
  generalize faceR b.face (kpt b t 2) (kpt b t 3) = fv
  generalize kpt b t 4 = ρ
  generalize (2 : ℝ) ^ b.K = U
  simp only [mulVec, dotProduct, Fin.sum_univ_three, dividedDisplacement_apply, cross_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, cons_val_zero, cons_val_one, cons_val_two,
    cons_val_fin_one, vecHead, vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Fin.isValue]
  refine ⟨by ring, by ring, by ring⟩

/-! ## The three instances -/

/-- The gap-leaf polynomial expressions. -/
def gapPE (b : Box) (S : ℤ × ℤ × ℤ) : GData PE :=
  gapGen PE.add PE.sub PE.mul PE.c PE.x b S

/-- A field of the gap data. -/
def _root_.Cayley.Checker.GData.get {R : Type} (g : GData R) : Fin 7 → R
  | 0 => g.b0 | 1 => g.b1 | 2 => g.b2 | 3 => g.kd
  | 4 => g.l0 | 5 => g.l1 | 6 => g.l2

theorem gapCore_get {R S : Type} (g : GData R) (f : R → S) (g' : GData S)
    (h : f g.b0 = g'.b0 ∧ f g.b1 = g'.b1 ∧
      f g.b2 = g'.b2 ∧ f g.kd = g'.kd ∧ f g.l0 = g'.l0 ∧ f g.l1 = g'.l1 ∧ f g.l2 = g'.l2)
    (k : Fin 7) : f (g.get k) = g'.get k := by
  obtain ⟨h3, h4, h5, h6, h7, h8, h9⟩ := h
  fin_cases k <;> assumption

/-- A map that commutes with the arithmetic commutes with `gapGen`. -/
theorem gapGen_map' {R S : Type} (addR subR mulR : R → R → R) (cR : ℤ → R) (xR : Fin 5 → R)
    (addS subS mulS : S → S → S) (cS : ℤ → S) (xS : Fin 5 → S) (f : R → S)
    (hadd : ∀ a b, f (addR a b) = addS (f a) (f b)) (hsub : ∀ a b, f (subR a b) = subS (f a) (f b))
    (hmul : ∀ a b, f (mulR a b) = mulS (f a) (f b)) (hc : ∀ z, f (cR z) = cS z)
    (hx : ∀ i, f (xR i) = xS i) (b : Box) (s : ℤ × ℤ × ℤ) (k : Fin 7) :
    f ((gapGen addR subR mulR cR xR b s).get k) =
      (gapGen addS subS mulS cS xS b s).get k := by
  have h := gapCore_map addR subR mulR cR xR addS subS mulS cS xS f hadd hsub hmul hc hx
    b.chart b.face (cR (p2 b.K)) (fun i => cR (b.c.getD i 0)) (fun i => cR (b.h.getD i 0))
    (cR s.1) (cR s.2.1) (cR s.2.2)
  simp only [hc] at h
  exact gapCore_get _ f _ h k

theorem gapPE_int (b : Box) (S : ℤ × ℤ × ℤ) (k : Fin 7) :
    ((gapPE b S).get k).ev (fun i => pX i.val) = (pGapData b S).get k :=
  gapGen_map' PE.add PE.sub PE.mul PE.c PE.x Int.add Int.sub Int.mul (fun z => z)
    (fun i => pX i.val) (PE.ev fun i => pX i.val) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => by simp [PE.ev]) (fun _ => rfl) b S k

theorem gapPE_real (b : Box) (S : ℤ × ℤ × ℤ) (t : Fin 5 → ℝ) (k : Fin 7) :
    ((gapPE b S).get k).ev t = (gapR b S t).get k :=
  gapGen_map' PE.add PE.sub PE.mul PE.c PE.x (· + ·) (· - ·) (· * ·) (fun z => (z : ℝ)) t
    (PE.ev t) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    b S k

/-- Coefficient-norm bounds of the gap-leaf polynomials (the `Nat` instance of `gapGen`). -/
def _root_.Cayley.Checker.gapNrm (b : Box) (S : Int × Int × Int) : GData Nat :=
  gapGen Nat.add Nat.add Nat.mul Int.natAbs (fun _ => 1) b S

theorem gapPE_nrm (b : Box) (S : ℤ × ℤ × ℤ) (k : Fin 7) :
    ((gapPE b S).get k).nrm = (gapNrm b S).get k :=
  gapGen_map' PE.add PE.sub PE.mul PE.c PE.x Nat.add Nat.add Nat.mul Int.natAbs (fun _ => 1)
    PE.nrm (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    b S k

/-! ## Degrees -/

/-- The degree instance of `gapGen`. -/
def gapDeg (b : Box) (S : ℤ × ℤ × ℤ) : GData (Fin 5 → ℕ) :=
  gapGen (fun a c i => max (a i) (c i)) (fun a c i => max (a i) (c i)) (fun a c i => a i + c i)
    (fun _ _ => 0) (fun j i => if j = i then 1 else 0) b S

theorem gapPE_deg (b : Box) (S : ℤ × ℤ × ℤ) (k : Fin 7) :
    (fun i => ((gapPE b S).get k).deg i) = (gapDeg b S).get k :=
  gapGen_map' PE.add PE.sub PE.mul PE.c PE.x _ _ _ _ _ (fun e i => e.deg i)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) b S k

/-- The degree instance only sees the chart and the face: every constant has degree `0`. -/
theorem gapDeg_data (b : Box) (S : ℤ × ℤ × ℤ) :
    gapDeg b S = gapDeg ⟨b.chart, b.face, 0, [], []⟩ (0, 0, 0) := rfl

theorem gapDeg_closed : ∀ chart < 5, ∀ face < 6, ∀ k : Fin 7, ∀ i : Fin 5,
    (gapDeg ⟨chart, face, 0, [], []⟩ (0, 0, 0)).get k i ≤ 2 := by
  decide +kernel

theorem gapDeg_le (b : Box) (hj : b.chart < 5) (hf : b.face < 6) (S : ℤ × ℤ × ℤ)
    (k : Fin 7) (i : Fin 5) : (gapDeg b S).get k i ≤ 2 := by
  rw [gapDeg_data]; exact gapDeg_closed _ hj _ hf k i

end Cayley

end
