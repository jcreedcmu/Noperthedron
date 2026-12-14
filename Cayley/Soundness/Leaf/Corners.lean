module

public import Cayley.Soundness.Bridge
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# A corner criterion for orbit exclusion

With a fixed competitor and sign the score is affine in each of the five
coordinates. The threshold is proportional to the length of the viewing
ray, so its convexity suffices for the same strict test throughout a box.
-/
namespace Cayley.Projective
open Matrix Real Noperthedron
open scoped Matrix
noncomputable section
set_option maxHeartbeats 800000
section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Interpolate in one coordinate. The signed score and the view
are affine in that coordinate. The norm is convex. -/
theorem interp {x y : V} {s t a b : ℝ} (hs : ‖x‖ < s) (ht : ‖y‖ < t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) :
    ‖a • x + b • y‖ < a * s + b * t := by
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
  rcases ha.eq_or_lt with rfl|hpos
  · simp only [zero_mul,zero_add] at h ⊢
    simpa [h] using ht
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hs hpos) (mul_le_mul_of_nonneg_left ht.le hb)

end

section

variable {ι V : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Corner tests suffice for any common signed comparison between
a multi-affine score and the norm of a multi-affine vector. -/
theorem corners (lo hi : ι → ℝ) (v : (ι → ℝ) → V) (score : (ι → ℝ) → ℝ)
    (aff : ∀ (p : ι → ℝ) (i : ι) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      let q := Function.update p i (a * lo i + b * hi i)
      let x := Function.update p i (lo i)
      let y := Function.update p i (hi i)
      v q = a • v x + b • v y ∧ score q = a * score x + b * score y)
    (hc : ∀ p : ι → ℝ, (∀ i, p i = lo i ∨ p i = hi i) → ‖v p‖ < score p)
    (p : ι → ℝ) (hp : ∀ i, lo i ≤ p i ∧ p i ≤ hi i) :
    ‖v p‖ < score p := by
  suffices ∀ s : Finset ι, ∀ q : ι → ℝ, (∀ i ∈ s, lo i ≤ q i ∧ q i ≤ hi i) →
      (∀ i ∉ s, q i = lo i ∨ q i = hi i) → ‖v q‖ < score q by
    exact this Finset.univ p (fun i _ => hp i) (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun q _ h => hc q fun i => h i (by simp)
  | @insert i s h ih =>
    intro q hq ho
    have step (t : ℝ) (ht : t = lo i ∨ t = hi i) :
        ‖v (Function.update q i t)‖ < score (Function.update q i t) := by
      apply ih
      · intro j hj
        have ne : j ≠ i := by rintro rfl; contradiction
        rw [Function.update_of_ne ne]
        exact hq j (Finset.mem_insert_of_mem hj)
      · intro j hj
        by_cases ne : j = i
        · subst j; simpa using ht
        rw [Function.update_of_ne ne]
        exact ho j (by simp [ne,hj])
    obtain ⟨hl,hu⟩ := hq i (by simp)
    have hxy := step (lo i) (Or.inl rfl)
    have hy := step (hi i) (Or.inr rfl)
    rcases (hl.trans hu).eq_or_lt with he|hle
    · rwa [show lo i = q i by linarith, Function.update_eq_self] at hxy
    let a := (hi i - q i) / (hi i - lo i)
    let b := (q i - lo i) / (hi i - lo i)
    have hd := sub_pos.mpr hle
    have ha := div_nonneg (sub_nonneg.mpr hu) hd.le
    have hb := div_nonneg (sub_nonneg.mpr hl) hd.le
    have hab : a + b = 1 := by unfold a b; field_simp; ring
    have he : a * lo i + b * hi i = q i := by unfold a b; field_simp; ring
    have hm := aff q i a b ha hb hab
    dsimp only at hm
    rw [he, Function.update_eq_self] at hm
    rw [hm.1, hm.2]
    exact interp hxy hy ha hb hab

end

def vec4 (q : H) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![q.w,q.x,q.y,q.z]

theorem norm4 (q : H) : ‖vec4 q‖^2 = q.sq := by
  simp [EuclideanSpace.real_norm_sq_eq,vec4,Fin.sum_univ_succ,Q4.sq,Q4.dot]
  ring

def mix (a b : ℝ) (x y : H) : H :=
  ⟨a*x.w+b*y.w,a*x.x+b*y.x,a*x.y+b*y.y,a*x.z+b*y.z⟩

theorem vec4_mix (a b : ℝ) (x y : H) :
    vec4 (mix a b x y) = a • vec4 x + b • vec4 y := by
  ext i; fin_cases i <;> simp [vec4,mix]

theorem mix_left (a b : ℝ) (x y z : H) :
    (mix a b x y).prod z = mix a b (x.prod z) (y.prod z) := by
  simp [mix,Q4.prod]; constructor <;> first | ring1 | (refine ⟨by ring,by ring,by ring⟩)

theorem mix_right (a b : ℝ) (x y z : H) :
    z.prod (mix a b x y) = mix a b (z.prod x) (z.prod y) := by
  simp [mix,Q4.prod]; constructor <;> first | ring1 | (refine ⟨by ring,by ring,by ring⟩)

theorem mix_dot (a b : ℝ) (x y z : H) :
    (mix a b x y).dot z = a*x.dot z+b*y.dot z := by
  simp only [mix,Q4.dot]; ring

def sight (e : Bool) (X : Fin 5 → ℝ) := ray e (view (X 0) (X 1))
def rot (j : Bool) (f : ℕ) (X : Fin 5 → ℝ) := pose j (rOf f X)

theorem sight_mix (e : Bool) (p : Fin 5 → ℝ) (i : Fin 5) (x y a b : ℝ) (h : a+b=1) :
    sight e (Function.update p i (a*x+b*y)) =
      mix a b (sight e (Function.update p i x)) (sight e (Function.update p i y)) := by
  rw [show b = 1-a by linarith]
  cases e <;> fin_cases i <;> simp [sight,ray,view,mix] <;>
    repeat' first | constructor | ring1

theorem rot_mix (j : Bool) (f : ℕ) (p : Fin 5 → ℝ) (i : Fin 5) (x y a b : ℝ) (h : a+b=1) :
    rot j f (Function.update p i (a*x+b*y)) =
      mix a b (rot j f (Function.update p i x)) (rot j f (Function.update p i y)) := by
  unfold rot pose
  rw [← mix_right]
  congr 1
  simp only [liftR,rOf,squash,faceR]
  generalize f / 2 = m
  generalize (if f % 2 = 0 then (1:ℝ) else -1) = s
  match m with
  | 0 | 1 | _ + 2 =>
    fin_cases i <;> simp [mix,h] <;> rw [show b = 1-a by linarith] <;>
      repeat' first | constructor | ring1


/-- The view and pose use disjoint coordinates. Thus their product is
also affine along every axis, despite being bilinear in its arguments. -/
theorem joint_mix (j e : Bool) (f : ℕ) (p : Fin 5 → ℝ) (i : Fin 5) (x y a b : ℝ)
    (h : a+b=1) :
    let w (t : ℝ) := (sight e (Function.update p i t)).prod (rot j f (Function.update p i t))
    w (a*x+b*y) = mix a b (w x) (w y) := by
  intro w
  unfold w
  by_cases hi : i < 2
  · rw [sight_mix e p i x y a b h,mix_left]
    fin_cases i <;> simp [rot,rOf] at *
  · rw [rot_mix j f p i x y a b h,mix_right]
    push Not at hi
    fin_cases i <;> simp [sight] at *

def tab (k : ℕ) : H := ⟨cosM k,0,0,sinM k⟩

def limit (j : Bool) := (base j).sq * 2^80 + 10^20 * 2^20

def sign (neg : Bool) : ℝ := if neg then -1 else 1

def Beats (j e d neg : Bool) (k f : ℕ) (X : Fin 5 → ℝ) : Prop :=
  ‖limit j • vec4 (sight e X)‖ <
    sign neg * comp (sight e X) (rot j f X) (tab k) (base d)

theorem beats_box {j e d neg k f} (lo hi : Fin 5 → ℝ)
    (hc : ∀ X, (∀ i, X i = lo i ∨ X i = hi i) → Beats j e d neg k f X)
    (X : Fin 5 → ℝ) (hx : ∀ i, lo i ≤ X i ∧ X i ≤ hi i) : Beats j e d neg k f X := by
  refine corners lo hi (fun p => limit j • vec4 (sight e p))
    (fun p => sign neg * comp (sight e p) (rot j f p) (tab k) (base d)) ?_ hc X hx
  intro p i a b _ _ h
  dsimp only
  constructor
  · rw [sight_mix _ _ _ _ _ _ _ h,vec4_mix,smul_add,smul_comm (limit j) a,smul_comm (limit j) b]
  · unfold comp
    have he := joint_mix j e f p i (lo i) (hi i) a b h
    dsimp only at he
    rw [he,mix_left,mix_dot]
    ring

end
end Cayley.Projective
end
