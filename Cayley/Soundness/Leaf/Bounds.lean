module

public import Cayley.Soundness.Leaf.GapSound
public import Cayley.Soundness.Leaf.Support

@[expose] public section

namespace Cayley.Projective
set_option exponentiation.threshold 1024
open Cayley.Pack Cayley.Checker Noperthedron Matrix
open scoped Matrix

def polynomial (b : Box) (S : ℤ × ℤ × ℤ) (a : Normal) (p : Bool) : PE :=
  form PE.add PE.sub PE.mul PE.c (gapPE b S) a p

variable (b : Box) (S : ℤ × ℤ × ℤ) (a : Normal) (p : Bool)

theorem polynomial_fits (hb : Inv b) : L3.Fits (polynomial b S a p) := by
  intro i
  have hd := gapPE_deg_le b S hb.chart hb.face
  have h0 := hd 0 i
  have h1 := hd 1 i
  have h2 := hd 2 i
  have h3 := hd 3 i
  have h4 := hd 4 i
  have h5 := hd 5 i
  have h6 := hd 6 i
  simp only [GData.get] at h0 h1 h2 h3 h4 h5 h6
  cases p <;> simp only [polynomial,form,PE.deg,L3,Bool.false_eq_true,ite_false,ite_true] <;>
    omega

theorem polynomial_int :
    (polynomial b S a p).ev pXv = form Int.add Int.sub Int.mul id (pGapData b S) a p := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := gapPE_fields_int b S
  cases p <;> simp only [polynomial, form, Bool.false_eq_true, ite_false, ite_true,
    PE.ev, h0,h1,h2,h3,h4,h5,h6, Int.cast_id, id_eq] <;> rfl

theorem polynomial_norm :
    (polynomial b S a p).nrm =
      form Nat.add Nat.add Nat.mul Int.natAbs (gapNrm b S) a p := by
  have hd : ∀ k, ((gapPE b S).get k).nrm = (gapNrm b S).get k :=
    gapPE_nrm b S
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  have h3 := hd 3
  have h4 := hd 4
  have h5 := hd 5
  have h6 := hd 6
  simp only [GData.get] at *
  cases p <;> simp only [polynomial, form, Bool.false_eq_true, ite_false, ite_true,
    PE.nrm, h0,h1,h2,h3,h4,h5,h6] <;> rfl

theorem polynomial_bound {pair : Option ℕ} {pos : Bool} (hb : Inv b)
    (ok : checkNormal b S pair a pos = true) {t : Fin 5 → ℝ} (ht : ∀ i, |t i| ≤ 1) :
    (margin b a pair.isSome : ℝ) ≤ (polynomial b S a pair.isSome).ev (tail3 t) := by
  simp only [checkNormal, Bool.and_eq_true, Nat.blt_eq] at ok
  have ht' : ∀ i, |tail3 t i| ≤ 1 := by
    intro i
    fin_cases i <;> simp [tail3,ht]
  apply bernGE_le (polynomial_fits _ _ _ _ hb) _ _ ht'
  · apply bern_room
    rw [polynomial_norm]
    exact ok.1.2
  · rw [polynomial_int]
    exact ok.2

noncomputable def weight (a : Normal) (x : V) := vec a ⬝ᵥ x

theorem weight_smul (s : ℝ) (x : V) : weight a (s • x) = s * weight a x := by
  rw [weight, dotProduct_smul, smul_eq_mul, weight]

theorem weight_sub (x y : V) : weight a (x-y) = weight a x - weight a y := dotProduct_sub _ _ _

theorem svec_eq : svec S = (2 : ℝ)^80 • sR S := by
  funext i
  simp only [sR, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem polynomial_real (hb : Inv b) (t : Fin 5 → ℝ) :
    let r := rOf b.face (kpt b t)
    (polynomial b S a false).ev (tail3 t) =
      kapJ b.chart * betaSc b * cayleyDenom (r 0) (r 1) (r 2) *
      (2^80 * weight a (Qm b.chart r *ᵥ sR S) - a.score) := by
  intro r
  obtain ⟨h0,h1,h2,h3,-,-,-⟩ := gapPE_fields_real b S (tail3 t)
  obtain ⟨e0,e1,e2,e3⟩ := gapR_beta b hb.chart S t
  let v := chartMR b.chart *ᵥ (cayleyNumeratorMatrix (r 0) (r 1) (r 2) *ᵥ svec S)
  have e : (polynomial b S a false).ev (tail3 t) = betaSc b * weight a v -
      a.score * (kapJ b.chart * betaSc b * cayleyDenom (r 0) (r 1) (r 2)) := by
    simp only [polynomial, form, Bool.false_eq_true, ite_false, PE.ev, h0,h1,h2,h3,e0,e1,e2,e3]
    change (a.x:ℝ) * (betaSc b * v 0) + a.y * (betaSc b * v 1) +
      a.z * (betaSc b * v 2) - _ = _
    simp [weight,vec,dotProduct,Fin.sum_univ_three,r]
    ring
  have hn : cayleyNumeratorMatrix (r 0) (r 1) (r 2) =
      cayleyDenom (r 0) (r 1) (r 2) • cayV r := cayleyNumeratorMatrix_eq_denom_smul _ _ _
  rw [e]
  simp only [v,hn,chartMR_eq _ hb.chart,svec_eq, Qm, ← mulVec_mulVec, smul_mulVec,
    mulVec_smul, weight_smul]
  ring

theorem polynomial_contact (hb : Inv b) (t : Fin 5 → ℝ) :
    let c := squash (faceR b.face (kpt b t 2) (kpt b t 3))
    (polynomial b S a true).ev (tail3 t) = kapJ b.chart * (4 * ((2:ℝ)^b.K)^3) * 2^80 *
      weight a (chartB b.chart *ᵥ dividedDisplacement c (kpt b t 4) (sR S)) := by
  intro c
  obtain ⟨-, -, -, -, h4,h5,h6⟩ := gapPE_fields_real b S (tail3 t)
  obtain ⟨e4,e5,e6⟩ := gapR_L b hb.chart S t
  let v := chartMR b.chart *ᵥ dividedDisplacement c (kpt b t 4) (svec S)
  have e : (polynomial b S a true).ev (tail3 t) = 4 * ((2:ℝ)^b.K)^3 * weight a v := by
    simp only [polynomial, form, ite_true, PE.ev, h4,h5,h6,e4,e5,e6]
    change (a.x:ℝ) * (4 * (2^b.K)^3 * v 0) + a.y * (4 * (2^b.K)^3 * v 1) +
      a.z * (4 * (2^b.K)^3 * v 2) = _
    simp [weight,vec,dotProduct,Fin.sum_univ_three]
    ring
  rw [e]
  simp only [v, chartMR_eq _ hb.chart,svec_eq, map_smul, smul_mulVec,mulVec_smul,weight_smul]
  ring

end Cayley.Projective

end
