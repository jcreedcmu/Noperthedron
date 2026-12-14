module

public import Cayley.Soundness.Leaf.Orbit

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
set_option maxHeartbeats 800000

theorem real_prod (x y : Q4 ℤ) :
    asReal (x.prod y) = (asReal x).prod (asReal y) := by simp [asReal,Q4.prod]

theorem real_dot (x y : Q4 ℤ) :
    (x.dot y : ℝ) = (asReal x).dot (asReal y) := by simp [asReal,Q4.dot]

theorem real_sq (x : Q4 ℤ) : (x.sq : ℝ) = (asReal x).sq := real_dot x x

theorem tester_eq (n l : Q4 ℤ) (j d : Bool) (k : ℕ) :
    ((tester n j d k).dot l : ℝ) =
      comp (asReal n) ((base j).prod (asReal l)) (tab k) (base d) := by
  have left (x y z : Q4 ℤ) : ((conjI x).prod z).dot y = (x.prod y).dot z := by
    simp only [conjI,Q4.prod,Q4.dot]; ring
  have right (x y z : Q4 ℤ) : x.dot (z.prod (conjI y)) = (x.prod y).dot z := by
    simp only [conjI,Q4.prod,Q4.dot]; ring
  have assoc (x y z : Q4 ℤ) : (x.prod y).prod z = x.prod (y.prod z) := by
    simp only [Q4.prod,Q4.mk.injEq]; exact ⟨by ring,by ring,by ring,by ring⟩
  simp only [tester,left,right,assoc n (Q4.base j) l,real_dot,real_prod]
  simp only [base,asReal,Int.cast_zero,comp,tab]

theorem ray_scaled {e : Bool} {U u v : ℤ} {X : Fin 5 → ℝ}
    (hu : (u : ℝ) = U * X 0) (hv : (v : ℝ) = U * X 1) :
    asReal (rayI e U u v) = (sight e X).times (128*(U:ℝ)*U) := by
  cases e <;> simp [rayI,asReal,sight,ray,view,Q4.times,hu,hv];
    repeat' first | constructor | ring1

theorem lift_scaled {f : ℕ} {U x y r : ℤ} {X : Fin 5 → ℝ}
    (hx : (x : ℝ) = U * X 2) (hy : (y : ℝ) = U * X 3) (hr : (r : ℝ) = U * X 4) :
    asReal (liftI f U x y r) = (liftR (rOf f X)).times (2*(U:ℝ)*U) := by
  simp only [liftI,gFace,rOf,squash,faceR]
  generalize f / 2 = m
  match m with
  | 0 | 1 | _ + 2 =>
    by_cases hs : f % 2 = 0 <;> simp [hs,asReal,liftR,Q4.times,hx,hy,hr] <;>
      repeat' first | constructor | ring1

theorem scale_comp (s t : ℝ) (n b l g c : H) :
    comp (n.times s) (b.prod (l.times t)) g c = s*t * comp n (b.prod l) g c := by
  have left (x y : H) : (x.times s).prod y = (x.prod y).times s := by
    simp only [Q4.prod,Q4.times,Q4.mk.injEq]; exact ⟨by ring,by ring,by ring,by ring⟩
  have right (x y : H) : x.prod (y.times t) = (x.prod y).times t := by
    simp only [Q4.prod,Q4.times,Q4.mk.injEq]; exact ⟨by ring,by ring,by ring,by ring⟩
  have left' (x y : H) : (x.times t).prod y = (x.prod y).times t := by
    simp only [Q4.prod,Q4.times,Q4.mk.injEq]; exact ⟨by ring,by ring,by ring,by ring⟩
  unfold comp
  rw [left,right,right,left,left']
  generalize (n.prod (b.prod l)).prod g = v
  simp only [Q4.times,Q4.dot]; ring

theorem scale_sq (s : ℝ) (n : H) : (n.times s).sq = s^2*n.sq := by
  simp only [Q4.times,Q4.dot,Q4.sq]; ring

theorem corner_beats {j e d neg : Bool} {k f : ℕ} {U u v x y r : ℤ} {X : Fin 5 → ℝ}
    (hU : 0 < (U:ℝ)) (hu : (u : ℝ) = U * X 0) (hv : (v : ℝ) = U * X 1)
    (hx : (x : ℝ) = U * X 2) (hy : (y : ℝ) = U * X 3) (hr : (r : ℝ) = U * X 4)
    (ok : let n := rayI e U u v
          let m := 2*U*U*((Q4.base j).sq*p2 80 + 10^20*p2 20)
          corner (tester n j d k) (n.sq * (m*m)) neg f U x y r = true) :
    Beats j e d neg k f X := by
  let s : ℝ := 128*U*U
  let t : ℝ := 2*U*U
  let n := rayI e U u v
  let m := 2*U*U*((Q4.base j).sq*p2 80 + 10^20*p2 20)
  let z := (tester n j d k).dot (liftI f U x y r)
  let w := if neg then -z else z
  have hp : 0 < s*t := by unfold s t; positivity
  have hw : (w:ℝ) = s*t * (sign neg * comp (sight e X) (rot j f X) (tab k) (base d)) := by
    have hz : (z:ℝ) = s*t * comp (sight e X) (rot j f X) (tab k) (base d) := by
      unfold z n
      rw [tester_eq,ray_scaled hu hv,lift_scaled hx hy hr,scale_comp]
      rfl
    cases neg <;> simp [w,hz,sign]
  have hm : (m:ℝ) = t*limit j := by
    simp only [m,t,limit,Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_ofNat,p2_cast,real_sq,base]
  have hn : (n.sq:ℝ) = s^2 * (sight e X).sq := by
    rw [real_sq,show asReal n = (sight e X).times s from ray_scaled hu hv,scale_sq]
  have hh : 0 < w ∧ n.sq*(m*m) < w*w := of_decide_eq_true ok
  have hpos : 0 < (w:ℝ) := by exact_mod_cast hh.1
  have hb : (n.sq:ℝ)*((m:ℝ)*m) < (w:ℝ)*w := by exact_mod_cast hh.2
  unfold Beats
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [← hw]
  apply (sq_lt_sq₀ (by positivity) hpos.le).mp
  rw [mul_pow,norm_smul,mul_pow ‖limit j‖,Real.norm_eq_abs,sq_abs,norm4]
  rw [hn,hm] at hb
  linarith only [hb]


theorem both_iff (b : Box) (i : ℕ) (p : ℤ → Bool) : both b i p = true ↔
    ∀ z, z = b.c.getD i 0 - b.h.getD i 0 ∨ z = b.c.getD i 0 + b.h.getD i 0 → p z = true := by
  simp only [both,Bool.and_eq_true]
  constructor
  · rintro ⟨h,k⟩ _ (rfl|rfl) <;> assumption
  · exact fun h => ⟨h _ (.inl rfl),h _ (.inr rfl)⟩

theorem domain_sound : DomainSound := by
  intro b _ code ok X hx hp
  obtain ⟨j,hj,hw⟩ := hp.admissible
  have hc : (b.chart == 1) = j := by rw [hj]; cases j <;> rfl
  rw [hj] at hp
  simp only [domain,frame,both_iff,hc] at ok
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
  refine beats_box lo hi ?_ X hb
  intro Y hy
  have ends (i : Fin 5) : ∃ z, (z = b.c.getD i 0 - b.h.getD i 0 ∨
      z = b.c.getD i 0 + b.h.getD i 0) ∧ (z : ℝ) = U * Y i := by
    rcases hy i with h|h
    · exact ⟨_,.inl rfl,by unfold lo at h; rw [h,mul_div_cancel₀ _ hu.ne']⟩
    · exact ⟨_,.inr rfl,by unfold hi at h; rw [h,mul_div_cancel₀ _ hu.ne']⟩
  obtain ⟨u,hu',eu⟩ := ends 0
  obtain ⟨v,hv',ev⟩ := ends 1
  obtain ⟨x,hx',ex⟩ := ends 2
  obtain ⟨y,hy',ey⟩ := ends 3
  obtain ⟨r,hr',er⟩ := ends 4
  exact corner_beats hu eu ev ex ey er (ok u hu' v hv' x hx' y hy' r hr')

end
end Cayley.Projective
end
