module

public import Cayley.Soundness.Leaf.DomSound
public import Cayley.Soundness.Leaf.Bounds

@[expose] public section

namespace Cayley.Projective
open Cayley.Pack Cayley.Checker Matrix
set_option exponentiation.threshold 1024

section map

variable {R S : Type} (addR subR mulR : R → R → R) (cR : ℤ → R) (xR : Fin 5 → R)
  (addS subS mulS : S → S → S) (cS : ℤ → S) (xS : Fin 5 → S) (f : R → S)
  (hadd : ∀ a b, f (addR a b) = addS (f a) (f b)) (hsub : ∀ a b, f (subR a b) = subS (f a) (f b))
  (hmul : ∀ a b, f (mulR a b) = mulS (f a) (f b)) (hc : ∀ z, f (cR z) = cS z)
  (hx : ∀ i, f (xR i) = xS i)
include hadd hsub hmul hc hx

omit hx in
theorem turnGen_map (u v U : R) :
    (turnGen addR subR mulR cR u v U).map f = turnGen addS subS mulS cS (f u) (f v) (f U) := by
  simp only [turnGen, NM.map, hadd, hsub, hmul, hc]

theorem orbitGen_map (b : Box) (e g a : ℕ) :
    f (orbitGen addR subR mulR cR xR b e g a).1 = (orbitGen addS subS mulS cS xS b e g a).1 ∧
      f (orbitGen addR subR mulR cR xR b e g a).2 = (orbitGen addS subS mulS cS xS b e g a).2 := by
  by_cases he : e = 0
  · simp only [orbitGen,he,ite_true]
    exact simpleOrbitGen_map addR subR mulR cR xR addS subS mulS cS xS f hadd hsub hmul hc hx b g a
  have ht := trGen_map addR mulR cR addS mulS cS f hadd hmul hc
  have hn := numGen_map addR subR mulR cR xR addS subS mulS cS xS f hadd hsub hmul hc hx b
  have hd := congrArg NM.d hn
  simp only [NM.map] at hd
  have hm := m3_map (addR := addR) (mulR := mulR) (cR := cR) (addS := addS) (mulS := mulS) (cS := cS)
    (f := f) (hadd := hadd) (hmul := hmul) (hc := hc)
  have hf := frob_map (addR := addR) (mulR := mulR) (addS := addS) (mulS := mulS) (f := f)
    (hadd := hadd) (hmul := hmul)
  have hh := turnGen_map (addR := addR) (subR := subR) (mulR := mulR) (cR := cR) (addS := addS)
    (subS := subS) (mulS := mulS) (cS := cS) (f := f) (hadd := hadd) (hsub := hsub) (hmul := hmul) (hc := hc)
  have hhd (u v U : R) : f (turnGen addR subR mulR cR u v U).d =
      (turnGen addS subS mulS cS (f u) (f v) (f U)).d := congrArg NM.d (hh u v U)
  simp only [orbitGen,ite_eq_right he]
  split_ifs <;> simp only [ht, hn, hd, hadd, hsub, hmul, hc, hx, and_self, hf, hh, hhd, hm, m3t_map]

end map

theorem orbitGen_deg (b : Box) (e g a : ℕ) :
    orbitGen dAdd dAdd dMul dC dX b e g a =
      orbitGen dAdd dAdd dMul dC dX ⟨b.chart, b.face, 0, [], []⟩ e 0 a := rfl

theorem orbit_deg_closed : ∀ chart < 5, ∀ face < 6, ∀ e < 2, ∀ i : Fin 5,
    (orbitGen dAdd dAdd dMul dC dX ⟨chart, face, 0, [], []⟩ e 0 0).1 i ≤ 2 ∧
    (orbitGen dAdd dAdd dMul dC dX ⟨chart, face, 0, [], []⟩ e 0 0).2 i ≤ 2 ∧
    (orbitGen dAdd dAdd dMul dC dX ⟨chart, face, 0, [], []⟩ e 0 4).1 i ≤ 2 ∧
    (orbitGen dAdd dAdd dMul dC dX ⟨chart, face, 0, [], []⟩ e 0 4).2 i ≤ 2 := by
  decide +kernel

def orbitPE (b : Box) (e g a : ℕ) : PE × PE := orbitGen PE.add PE.sub PE.mul PE.c PE.x b e g a

theorem orbitPE_ev {R : Type} [CommRing R] (v : Fin 5 → R) (b : Box) (e g a : ℕ) :
    ((orbitPE b e g a).1.ev v = (orbitGen (· + ·) (· - ·) (· * ·) (fun z => (z : R)) v b e g a).1) ∧
      ((orbitPE b e g a).2.ev v = (orbitGen (· + ·) (· - ·) (· * ·) (fun z => (z : R)) v b e g a).2) :=
  orbitGen_map PE.add PE.sub PE.mul PE.c PE.x (· + ·) (· - ·) (· * ·) (fun z => (z : R)) v (PE.ev v)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) b e g a

theorem orbitPE_nrm (b : Box) (e g a : ℕ) :
    (orbitPE b e g a).1.nrm = (orbitGen Nat.add Nat.add Nat.mul Int.natAbs (fun _ => 1) b e g a).1 ∧
      (orbitPE b e g a).2.nrm = (orbitGen Nat.add Nat.add Nat.mul Int.natAbs (fun _ => 1) b e g a).2 :=
  orbitGen_map PE.add PE.sub PE.mul PE.c PE.x Nat.add Nat.add Nat.mul Int.natAbs (fun _ => 1) PE.nrm
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) b e g a

theorem orbitPE_deg (b : Box) (hj : b.chart < 5) (hf : b.face < 6) (e : ℕ) (he : e < 2) (g a : ℕ)
    (ha : a = 0 ∨ a = 4) (i : Fin 5) :
    (orbitPE b e g a).1.deg i ≤ 2 ∧ (orbitPE b e g a).2.deg i ≤ 2 := by
  obtain ⟨h1, h2⟩ := orbitGen_map PE.add PE.sub PE.mul PE.c PE.x dAdd dAdd dMul dC dX
    (fun e i => e.deg i) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => rfl) b e g a
  have h1i := congrFun h1 i
  have h2i := congrFun h2 i
  rw [orbitGen_deg] at h1i h2i
  obtain ⟨c1, c2, c3, c4⟩ := orbit_deg_closed _ hj _ hf _ he i
  simp only [orbitPE]
  rw [h1i, h2i]
  rcases ha with rfl | rfl
  · exact ⟨c1, c2⟩
  · exact ⟨c3, c4⟩

theorem chart_sound (b : Box) (hj : b.chart < 5) (hf : b.face < 6) {k : ℕ} (hk : k < 5)
    (h : chart b k = true) {t : Fin 5 → ℝ} (ht : ∀ i, |t i| ≤ 1) :
    trace ((chartB b.chart)ᵀ * Qm b.chart (rOf (kblow b.chart) b.face (kpt b t))) <
      trace ((chartB k)ᵀ * Qm b.chart (rOf (kblow b.chart) b.face (kpt b t))) := by
  simp only [chart,Bool.and_eq_true,Nat.blt_eq] at h
  have hl : (1:ℝ) ≤ (chartPE b k).ev t := by
    have hn := chartPE_fits b hj hf k hk
    have hm := (bern_room h.1)
    rw [← chartPE_nrm] at hm
    simpa only [Int.cast_one] using bernGE_le hn hm (by rw [chartPE_int]; exact h.2) ht (m := 1)
  rw [chartPE_real,chartR_eq b hj k hk t] at hl
  have h0 := (zero_lt_one : (0:ℝ) < 1)
  set r := rOf (kblow b.chart) b.face (kpt b t)
  have hκ1 := kapJ_ge b.chart
  have hκ2 := kapJ_ge k
  have hB : 0 < betaSc b := by unfold betaSc; split_ifs <;> positivity
  have hD := cayleyDenom_pos (r 0) (r 1) (r 2)
  have hK : 0 < kapJ b.chart ^ 2 * kapJ k * (betaSc b * cayleyDenom (r 0) (r 1) (r 2)) := by positivity
  have := lt_of_lt_of_le h0 hl
  have := (pos_iff_pos_of_mul_pos this).1 hK
  linarith

theorem orbit_bounds (b : Box) (hb : Inv b) {e g a : ℕ} (he : e < 2)
    (ha : a = 0 ∨ a = 4) (h : orbit b e g a = true) {t : Fin 5 → ℝ}
    (ht : ∀ i, |t i| ≤ 1) :
    let r := orbitGen (· + ·) (· - ·) (· * ·) (fun z => (z : ℝ)) t b e g a
    (orbitError b e : ℝ) < r.1 ∧ (orbitError b e : ℝ) < r.2 := by
  simp only [orbit,Bool.and_eq_true,Nat.blt_eq] at h
  obtain ⟨⟨⟨n1,n2⟩,p1⟩,p2⟩ := h
  have hd := orbitPE_deg b hb.chart hb.face e he g a ha
  obtain ⟨m1,m2⟩ := orbitPE_nrm b e g a
  have f1 : L3.Fits (orbitPE b e g a).1 := fun i => Nat.lt_succ_of_le (hd i).1
  have f2 : L3.Fits (orbitPE b e g a).2 := fun i => Nat.lt_succ_of_le (hd i).2
  rw [← m1] at n1
  rw [← m2] at n2
  obtain ⟨i1,i2⟩ := orbitPE_ev pXv b e g a
  have h1 := bernGE_le f1 (bern_room n1) (m := orbitError b e + 1) (by rw [i1]; exact p1) ht
  have h2 := bernGE_le f2 (bern_room n2) (m := orbitError b e + 1) (by rw [i2]; exact p2) ht
  obtain ⟨r1,r2⟩ := orbitPE_ev t b e g a
  have hlt : (orbitError b e : ℝ) < ((orbitError b e + 1 : ℤ) : ℝ) := by simp
  rw [r1] at h1
  rw [r2] at h2
  exact ⟨hlt.trans_le h1, hlt.trans_le h2⟩

end Cayley.Projective

end
