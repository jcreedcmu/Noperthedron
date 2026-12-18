module

public import Cayley.Soundness.Bridge
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# A corner criterion for orbit exclusion

At a fixed pose, a winning competitor must beat a norm by a linear
functional of the viewing ray. That strict inequality survives convex
combinations. The view is affine along each side of its rectangle.
-/
namespace Cayley.Projective
open Matrix Real Noperthedron
open scoped Matrix
noncomputable section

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

theorem mix_dot (a b : ℝ) (x y z : H) :
    (mix a b x y).dot z = a*x.dot z+b*y.dot z := by
  simp only [mix,Q4.dot]; ring

def tab (k : ℕ) : H := ⟨cosM k,0,0,sinM k⟩

def limit (j : Bool) := (base j).sq * 2^80 + 10^20 * 2^20

def sign (neg : Bool) : ℝ := if neg then -1 else 1

def Beats (j d neg : Bool) (k : ℕ) (n q : H) : Prop :=
  ‖limit j • vec4 n‖ < sign neg * comp n q (tab k) (base d)

theorem beats_mix {j d neg k n n' q} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1)
    (hn : Beats j d neg k n q) (hn' : Beats j d neg k n' q) :
    Beats j d neg k (mix a b n n') q := by
  unfold Beats comp
  rw [vec4_mix, smul_add, smul_comm (limit j) a, smul_comm (limit j) b,
    mix_left, mix_left, mix_dot]
  convert interp hn hn' ha hb h using 1
  unfold comp
  ring

/-- Interpolate twice, once on each axis of the viewing rectangle. -/
theorem beats_box {j d neg k q u v u₀ u₁ v₀ v₁} (e : Bool)
    (hu : u ∈ Set.Icc u₀ u₁) (hv : v ∈ Set.Icc v₀ v₁)
    (hc : ∀ x, x = u₀ ∨ x = u₁ → ∀ y, y = v₀ ∨ y = v₁ →
      Beats j d neg k (ray e (view x y)) q) :
    Beats j d neg k (ray e (view u v)) q := by
  obtain ⟨a,b,ha,hb,h,rfl⟩ := Icc_subset_segment hu
  obtain ⟨c,d',hc',hd',h',rfl⟩ := Icc_subset_segment hv
  have first (y : ℝ) : ray e (view (a • u₀ + b • u₁) y) =
      mix a b (ray e (view u₀ y)) (ray e (view u₁ y)) := by
    rw [show b = 1-a by linarith]
    cases e <;> simp [ray,view,mix]; repeat' first | constructor | ring1
  have second (x : ℝ) : ray e (view x (c • v₀ + d' • v₁)) =
      mix c d' (ray e (view x v₀)) (ray e (view x v₁)) := by
    rw [show d' = 1-c by linarith]
    cases e <;> simp [ray,view,mix]; repeat' first | constructor | ring1
  rw [first, second, second]
  apply beats_mix ha hb h <;> apply beats_mix hc' hd' h' <;>
    apply hc <;> simp

end
end Cayley.Projective
end
