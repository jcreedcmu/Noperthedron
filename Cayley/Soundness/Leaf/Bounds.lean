module

public import Cayley.Soundness.Leaf.Polar
public import Cayley.Soundness.Leaf.Support

@[expose] public section

namespace Cayley.Polar
open Checker
noncomputable section
set_option maxHeartbeats 1000000

def weights (t : ℝ) := ((1-t)/2,(1+t)/2)

theorem cube_nonneg {F : Lift ℝ → ℝ} (hf : Linear F) {x y r : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hr : |r| ≤ 1) {p : ℕ → Lift ℝ}
    (hp : ∀ i < 8, 0 ≤ F (p i)) :
    0 ≤ F (cube (weights x) (weights y) (weights r) p) := by
  have step (t : ℝ) (ht : |t| ≤ 1) (u v : Lift ℝ) (hu : 0 ≤ F u) (hv : 0 ≤ F v) :
      0 ≤ F (mix (weights t) u v) := by
    rw [hf]
    rw [abs_le] at ht
    exact add_nonneg (mul_nonneg (by simp [weights]; linarith) hu)
      (mul_nonneg (by simp [weights]; linarith) hv)
  unfold cube
  apply step _ hy <;> apply step _ hx <;> apply step _ hr <;> exact hp _ (by decide)

def realV (p : Lift ℤ) : Lift ℝ := ⟨p.w,p.x,p.y,p.z,p.r⟩

theorem cast_face (f : ℕ) (d x y u r : ℤ) :
    realV (liftFace f d x y u r) = liftFace f (d:ℝ) x y u r := by
  simp only [liftFace,gFace]
  split_ifs <;> simp [realV]

def atPose (r : Fin 3 → ℝ) (ρ : ℝ) : Lift ℝ := ⟨1,r 0,r 1,r 2,ρ⟩

theorem real_cube (b : Box) (t : Fin 5 → ℝ) :
    cube (weights (t 2)) (weights (t 3)) (weights (t 4)) (fun i => realV (vertex b i)) =
      mix (2*(2:ℝ)^b.K*2^b.K,0) (atPose (rOf b.face (kpt b t)) (kpt b t 4))
        (atPose (rOf b.face (kpt b t)) (kpt b t 4)) := by
  let U := (2:ℝ)^b.K
  have he :
      cube (weights (t 2)) (weights (t 3)) (weights (t 4)) (fun i => realV (vertex b i)) =
      liftFace b.face U (U*kpt b t 2) (U*kpt b t 3) U (U*kpt b t 4) := by
    norm_num [cube,vertex,edge,cast_face,mix_rad,mix_dir,weights,p2,U,kpt]
    congr 1 <;> field_simp <;> ring
  rw [he]
  change _ = mix (2*U*U,0) _ _
  generalize kpt b t = X
  simp only [liftFace,gFace,atPose,rOf,squash,faceR]
  generalize b.face/2 = m
  match m with
  | 0 | 1 | _ + 2 =>
    by_cases hs : b.face % 2 = 0 <;> simp [hs,mix] <;> repeat' first | apply And.intro | apply Or.inl | ring1

theorem cast_eval (A : Form) (p q : Lift ℤ) :
    ((A.eval p q : ℤ) : ℝ) = A.eval (realV p) (realV q) := by
  simp only [Form.eval,gapScore,polarImage,realV,Int.cast_id]
  generalize chartMI 1 = M
  split_ifs <;> simp

theorem diagonal {b : Box} {S : ℤ × ℤ × ℤ} {pair : Bool} {a : Normal} (hb : Inv b)
    (ok : polar (polarData b S pair) a = true)
    {t : Fin 5 → ℝ} (ht : ∀ i, |t i| ≤ 1) :
    let p := atPose (rOf b.face (kpt b t)) (kpt b t 4)
    0 ≤ (Form.mk b.chart S pair a).eval p p := by
  intro p
  let q := cube (weights (t 2)) (weights (t 3)) (weights (t 4)) (fun i => realV (vertex b i))
  let A := Form.mk b.chart S pair a
  have h : 0 ≤ A.eval q q := by
    apply cube_nonneg (left _ _) (ht 2) (ht 3) (ht 4)
    intro i hi
    apply cube_nonneg (right _ _) (ht 2) (ht 3) (ht 4)
    intro j hj
    rw [← cast_eval]
    exact_mod_cast entries hb ok i j hi hj
  unfold q at h
  rw [real_cube] at h
  have hl := left (R := ℝ) A
  have hr := right A p
  unfold Linear at hl hr
  dsimp only at hl
  rw [hl,hr] at h
  simp only [zero_mul,add_zero] at h
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h (by positivity)) (by positivity)

end
end Cayley.Polar

namespace Cayley

theorem p2_cast (k : ℕ) : ((Checker.p2 k : ℤ) : ℝ) = 2 ^ k := by simp [Checker.p2]

end Cayley

namespace Cayley.Projective
open Cayley.Checker Noperthedron Matrix
open scoped Matrix

variable (b : Box) (S : ℤ × ℤ × ℤ) (a : Normal)
noncomputable def weight (a : Normal) (x : V) := vec a ⬝ᵥ x

theorem weight_smul (s : ℝ) (x : V) : weight a (s • x) = s * weight a x := by
  rw [weight, dotProduct_smul, smul_eq_mul, weight]

theorem weight_sub (x y : V) : weight a (x-y) = weight a x - weight a y := dotProduct_sub _ _ _

theorem svec_eq : svec S = (2 : ℝ)^80 • sR S := by
  funext i
  simp only [sR, Pi.smul_apply, smul_eq_mul]
  field_simp

set_option maxHeartbeats 1200000 in
theorem form_real (hb : Inv b) (pair : Bool) (r : V) (ρ : ℝ) :
    let p := Polar.atPose r ρ
    let D := cayleyDenom (r 0) (r 1) (r 2)
    (Polar.Form.mk b.chart S pair a).eval p p =
      kapJ b.chart * (D * (2^80 * weight a (Qm b.chart r *ᵥ sR S) -
        (if pair then 2^80 * weight a (chartB b.chart *ᵥ sR S) else (a.score:ℝ))) -
          (if pair then 2*ρ else 1) * (128*(a.err:ℝ))) := by
  intro p D
  let N := cayleyNumeratorMatrix (r 0) (r 1) (r 2)
  have he : (Polar.Form.mk b.chart S pair a).eval p p =
      weight a (chartMR b.chart *ᵥ (N *ᵥ svec S)) -
      D * (if pair then weight a (chartMR b.chart *ᵥ svec S) else kapJ b.chart*a.score) -
      (if pair then 2*ρ else 1) * (128*kapJ b.chart*a.err) := by
    generalize hj : b.chart = j
    have hlt : j < 2 := hj ▸ hb.chart
    interval_cases j <;> cases pair <;>
      simp [Polar.Form.eval,gapScore,polarImage,p,Polar.atPose,svec,N,D,cayleyNumeratorMatrix,
        cayleyDenom,kapJ,chartMR,chartMI,weight,vec,dotProduct,Fin.sum_univ_three] <;> ring
  have hn : N = D • cayV r := cayleyNumeratorMatrix_eq_denom_smul _ _ _
  rw [he]
  cases pair <;> simp only [hn,chartMR_eq _ hb.chart,svec_eq, Qm, ← mulVec_mulVec,
    smul_mulVec, mulVec_smul, weight_smul,Bool.false_eq_true,ite_false,ite_true] <;> ring

theorem gap_bound {pair : Option ℕ} {pos : Bool} (hb : Inv b)
    (ok : checkNormal b (polarData b S pair.isSome) pair a pos = true) {t : Fin 5 → ℝ} (ht : ∀ i, |t i| ≤ 1) :
    let X := kpt b t
    let r := rOf b.face X
    let D := cayleyDenom (r 0) (r 1) (r 2)
    (if pair.isSome then 2 * X 4 else 1) * (128*(a.err:ℝ)) ≤
      D * (2^80 * weight a (Qm b.chart r *ᵥ sR S) -
        (if pair.isSome then 2^80 * weight a (chartB b.chart *ᵥ sR S) else (a.score:ℝ))) := by
  simp only [checkNormal,Bool.and_eq_true] at ok
  have h := Polar.diagonal hb ok.2 ht
  dsimp only at h
  rw [form_real _ _ _ hb] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (lt_of_lt_of_le zero_lt_one (kapJ_ge _)))

end Cayley.Projective
end
