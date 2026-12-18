module

public import Cayley.Soundness.Leaf.Orbit
public import Cayley.Soundness.Leaf.View

@[expose] public section

/-!
# Integer corner checks imply orbit exclusion

At a corner we clear the two positive denominators 128 U² and 2 U²
of the viewing ray and the pose. The sign is fixed across the box.
-/
namespace Cayley.Projective
open Cayley.Checker Matrix
open scoped Matrix
noncomputable section

theorem p2_cast (k : ℕ) : ((p2 k : ℤ) : ℝ) = 2 ^ k := by simp [p2]

theorem real_prod (x y : Q4 ℤ) :
    asReal (x.prod y) = (asReal x).prod (asReal y) := by simp [asReal,Q4.prod]

theorem real_dot (x y : Q4 ℤ) :
    (x.dot y : ℝ) = (asReal x).dot (asReal y) := by simp [asReal,Q4.dot]

theorem real_sq (x : Q4 ℤ) : (x.sq : ℝ) = (asReal x).sq := real_dot x x

theorem tester_eq (n : Q4 ℤ) (l : H) (j d : Bool) (k : ℕ) :
    (asReal (tester n j d k)).dot l =
      comp (asReal n) ((base j).prod l) (tab k) (base d) := by
  let conj (q : H) : H := ⟨q.w,-q.x,-q.y,-q.z⟩
  have left (x y z : H) : ((conj x).prod z).dot y = (x.prod y).dot z := by
    simp only [conj,Q4.prod,Q4.dot]; ring
  have right (x y z : H) : x.dot (z.prod (conj y)) = (x.prod y).dot z := by
    simp only [conj,Q4.prod,Q4.dot]; ring
  have assoc (x y z : H) : (x.prod y).prod z = x.prod (y.prod z) := by
    simp only [Q4.prod,Q4.mk.injEq]; exact ⟨by ring,by ring,by ring,by ring⟩
  have hc (q : Q4 ℤ) : asReal (conjI q) = conj (asReal q) := by simp [conjI,asReal,conj]
  simp only [tester,real_prod,hc,left,right,assoc (asReal n) _ l,base,comp]
  simp [asReal,tab]

theorem ray_scaled {e : Bool} {U u v : ℤ} {x y : ℝ}
    (hu : (u : ℝ) = U * x) (hv : (v : ℝ) = U * y) :
    asReal (rayI e U u v) = (ray e (view x y)).times (128*(U:ℝ)*U) := by
  cases e <;> simp [rayI,asReal,ray,view,Q4.times,hu,hv];
    repeat' first | constructor | ring1

/-- At a fixed view, minimize the two free direction terms independently.
Multiplying by the nonnegative radius preserves this lower bound. -/
theorem poseMin_le {b : Box} {X : Fin 5 → ℝ} (hx : X ∈ b.pts) (hr : 0 ≤ X 4) (t : Q4 ℤ) :
    (poseMin b t : ℝ) ≤ 2*(p2 b.K : ℝ)*p2 b.K * (asReal t).dot (liftR (rOf b.face X)) := by
  let U := p2 b.K
  have term (i : Fin 5) (m : ℤ) : (minTerm b i m : ℝ) ≤ m * ((U:ℝ) * X i) := by
    simp only [minTerm, U, p2_cast, Int.cast_sub, Int.cast_mul, Int.natCast_natAbs, Int.cast_abs]
    exact lower _ _ _ _ (hx i)
  generalize eq : faceCoeffs b.face t = p
  obtain ⟨a,x,y⟩ := p
  let s := if b.face % 2 = 0 then U else -U
  let m := a*s + minTerm b 2 x + minTerm b 3 y
  have hm : (m:ℝ) ≤ a*(s:ℝ) + x*((U:ℝ)*X 2) + y*((U:ℝ)*X 3) := by
    simp only [m, Int.cast_add, Int.cast_mul]
    exact add_le_add (add_le_add_right (term 2 x) _) (term 3 y)
  have hU : 0 < (U:ℝ) := by unfold U; rw [p2_cast]; positivity
  rw [poseMin, eq]
  change ((2*U*U*t.w + minTerm b 4 m : ℤ) : ℝ) ≤ _
  rw [Int.cast_add]
  have radial := (term 4 m).trans (mul_le_mul_of_nonneg_right hm (mul_nonneg hU.le hr))
  refine (add_le_add_right radial _).trans_eq ?_
  simp only [s,U,faceCoeffs,rOf,squash,faceR] at eq ⊢
  generalize b.face / 2 = f at eq ⊢
  match f with
  | 0 | 1 | _ + 2 =>
    simp at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    split_ifs <;> simp [asReal,liftR,Q4.dot] <;> ring

theorem scale_comp (s : ℝ) (n q g c : H) :
    comp (n.times s) q g c = s * comp n q g c := by
  have left (x y : H) : (x.times s).prod y = (x.prod y).times s := by
    simp only [Q4.prod,Q4.times,Q4.mk.injEq]; exact ⟨by ring,by ring,by ring,by ring⟩
  unfold comp
  rw [left,left]
  simp only [Q4.times,Q4.dot]; ring

theorem scale_sq (s : ℝ) (n : H) : (n.times s).sq = s^2*n.sq := by
  simp only [Q4.times,Q4.dot,Q4.sq]; ring

theorem corner_beats {b : Box} {j e d neg : Bool} {k : ℕ} {u v : ℤ} {x y : ℝ}
    {X : Fin 5 → ℝ} (hx : X ∈ b.pts) (hr : 0 ≤ X 4)
    (hu : (u:ℝ) = p2 b.K * x) (hv : (v:ℝ) = p2 b.K * y)
    (ok : frame b j e d neg k u v = true) :
    Beats j d neg k (ray e (view x y)) (pose j (rOf b.face X)) := by
  let U := p2 b.K
  let s : ℝ := 128*U*U
  let t : ℝ := 2*U*U
  let n := rayI e U u v
  let m := 2*U*U*((Q4.base j).sq*p2 80 + 10^20*p2 20)
  let z := tester n j d k
  let w := poseMin b (if neg then z.times (-1) else z)
  have hU : 0 < (U:ℝ) := by unfold U; rw [p2_cast]; positivity
  have hp : 0 < s*t := by unfold s t; positivity
  have hw : (w:ℝ) ≤ s*t * (sign neg *
      comp (ray e (view x y)) (pose j (rOf b.face X)) (tab k) (base d)) := by
    refine (poseMin_le hx hr _).trans_eq ?_
    have hz : (asReal z).dot (liftR (rOf b.face X)) =
        s * comp (ray e (view x y)) (pose j (rOf b.face X)) (tab k) (base d) := by
      unfold z n
      rw [tester_eq,ray_scaled hu hv,scale_comp]
      rfl
    have hneg (l : H) : (asReal (z.times (-1))).dot l = -(asReal z).dot l := by
      simp [Q4.times,asReal,Q4.dot]; ring
    cases neg <;> simp only [Bool.false_eq_true, ite_false, ite_true, hneg, hz, sign, t, U] <;> ring
  have hm : (m:ℝ) = t*limit j := by
    simp only [m,t,limit,Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_ofNat,p2_cast,real_sq,base]
  have hn : (n.sq:ℝ) = s^2 * (ray e (view x y)).sq := by
    rw [real_sq,show asReal n = (ray e (view x y)).times s from ray_scaled hu hv,scale_sq]
  have hh : 0 < w ∧ n.sq*(m*m) < w*w := of_decide_eq_true ok
  have hpos : 0 < (w:ℝ) := by exact_mod_cast hh.1
  have hb : (n.sq:ℝ)*((m:ℝ)*m) < (w:ℝ)*w := by exact_mod_cast hh.2
  unfold Beats
  apply lt_of_mul_lt_mul_left _ hp.le
  refine lt_of_lt_of_le ?_ hw
  apply (sq_lt_sq₀ (by positivity) hpos.le).mp
  rw [mul_pow,norm_smul,mul_pow ‖limit j‖,Real.norm_eq_abs,sq_abs,norm4]
  rw [hn,hm] at hb
  linarith only [hb]
theorem domain_sound : DomainSound := by
  intro b _ code ok X hx hp
  obtain ⟨j,hj,hw⟩ := hp.admissible
  have hc : (b.chart == 1) = j := by rw [hj]; cases j <;> rfl
  rw [hj] at hp
  simp only [domain,both,Bool.and_eq_true,hc] at ok
  let U := p2 b.K
  have hu : 0 < (U:ℝ) := by unfold U; rw [p2_cast]; positivity
  let lo (i : Fin 5) := ((b.c.getD i 0 - b.h.getD i 0 : ℤ) : ℝ) / U
  let hi (i : Fin 5) := ((b.c.getD i 0 + b.h.getD i 0 : ℤ) : ℝ) / U
  have hb (i) : lo i ≤ X i ∧ X i ≤ hi i := by
    have h := abs_le.mp (hx i)
    unfold lo hi
    rw [div_le_iff₀ hu,le_div_iff₀ hu,Int.cast_sub,Int.cast_add]
    unfold U
    rw [p2_cast]
    constructor <;> linarith
  apply no_winner (e := decide (30 ≤ code % 60)) (d := code % 2 == 1)
    (neg := decide (60 ≤ code)) (k := code % 30 / 2) hp hw (by omega)
  refine beats_box _ (hb 0) (hb 1) ?_
  have endpoint (z : ℤ) : (z:ℝ) = U * ((z:ℝ) / U) := (mul_div_cancel₀ _ hu.ne').symm
  rintro x (rfl|rfl) y (rfl|rfl)
  · exact corner_beats hx hp.radial.1 (endpoint _) (endpoint _) ok.1.1
  · exact corner_beats hx hp.radial.1 (endpoint _) (endpoint _) ok.1.2
  · exact corner_beats hx hp.radial.1 (endpoint _) (endpoint _) ok.2.1
  · exact corner_beats hx hp.radial.1 (endpoint _) (endpoint _) ok.2.2

end
end Cayley.Projective
end
