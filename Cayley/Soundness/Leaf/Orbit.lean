module

public import Cayley.Soundness.Leaf.Corners
public import Cayley.Soundness.Leaf.Gap

@[expose] public section

/-!
# Removing the rounding margin from the signed score

The only approximation in an orbit leaf is the axial quaternion. Its error
is bounded before composition, then multiplied by the lengths of the other
three factors. There is no need to approximate a rotation matrix.
-/
namespace Cayley.Projective
open Real Noperthedron
noncomputable section

theorem norm_prod (x y : H) : ‖vec4 (x.prod y)‖ = ‖vec4 x‖ * ‖vec4 y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,norm4,norm4,norm4,prod_sq]

theorem dot_bound (x y : H) : |x.dot y| ≤ ‖vec4 x‖ * ‖vec4 y‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,norm4,norm4]
  let z : H := ⟨y.w,-y.x,-y.y,-y.z⟩
  have hz : z.sq = y.sq := by simp [z,Q4.sq,Q4.dot]
  have he : (x.prod z).w = x.dot y := by simp [z,Q4.prod,Q4.dot]
  rw [← hz,← prod_sq,← he]
  generalize x.prod z = v
  unfold Q4.sq Q4.dot
  nlinarith [sq_nonneg v.x,sq_nonneg v.y,sq_nonneg v.z]

theorem norm_base (j : Bool) : ‖vec4 (base j)‖ ≤ 10^10 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm4]
  cases j <;> norm_num [base,asReal,Q4.base,Q4.sq,Q4.dot]

def delta (k : ℕ) : H :=
  ⟨(cosM k : ℝ) - 2^80*cos (k*θ₁),0,0,(sinM k : ℝ) - 2^80*sin (k*θ₁)⟩

theorem norm_delta (k : ℕ) (hk : k < 15) : ‖vec4 (delta k)‖ ≤ 2^10 := by
  have hc := cos_tab_err k hk
  have hs := sin_tab_err k hk
  rw [show 2 * π * k / 15 = k * θ₁ by unfold θ₁; ring,abs_le] at hc hs
  have aux (x : ℝ) (h : -512 ≤ x ∧ x ≤ 512) : x^2 ≤ 512^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (show 0 ≤ 512+x by linarith)]
  have h1 := aux ((cosM k : ℝ) - 2^80*cos (k*θ₁)) (by constructor <;> linarith)
  have h2 := aux ((sinM k : ℝ) - 2^80*sin (k*θ₁)) (by constructor <;> linarith)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm4]
  simp only [delta,Q4.sq,Q4.dot]
  linarith

theorem tab_identity (n q c : H) (k : ℕ) :
    comp n q (tab k) c = 2^80 * comp n q (axial k) c + comp n q (delta k) c := by
  unfold comp
  generalize n.prod q = z
  simp only [tab,axial,delta,Q4.prod,Q4.dot]
  ring

theorem norm_rot {j f X} (hp : PointOK (idx j) f X) : ‖vec4 (rot j f X)‖ ≤ 10^10 * 4 := by
  unfold rot pose
  rw [norm_prod]
  refine mul_le_mul (norm_base _) ?_ (norm_nonneg _) (by positivity)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm4]
  have h := hp.denom.2
  simp only [liftR,Q4.sq,Q4.dot,cayleyDenom] at *
  linarith

theorem no_winner {j e d neg k f X} (hp : PointOK (idx j) f X)
    (hw : Wins j (rOf f X) (view (X 0) (X 1))) (hk : k < 15)
    (h : Beats j e d neg k f X) : False := by
  let n := sight e X
  let q := rot j f X
  have he : |comp n q (delta k) (base d)| ≤ ‖vec4 n‖ * (10^20 * 2^20) := by
    refine (dot_bound _ _).trans ?_
    rw [norm_prod,norm_prod]
    calc
      _ ≤ ‖vec4 n‖ * (10^10*4) * 2^10 * 10^10 := by
        have hq : ‖vec4 q‖ ≤ 10^10 * 4 := norm_rot hp
        gcongr
        · exact norm_delta _ hk
        · exact norm_base _
      _ ≤ _ := by rw [mul_assoc,mul_assoc,mul_assoc]; apply mul_le_mul_of_nonneg_left _ (norm_nonneg _); norm_num
  have hl : 0 < (base j).sq := (base_rep j).1
  have hm : |comp n q (axial k) (base d)| ≤ ‖vec4 n‖ * (base j).sq := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow,norm4]
    exact hw e k d
  have ht := add_le_add (mul_le_mul_of_nonneg_left hm
    (by positivity : (0:ℝ) ≤ 2^80)) he
  change ‖limit j • vec4 n‖ < sign neg * comp n q (tab k) (base d) at h
  rw [norm_smul,Real.norm_eq_abs,limit,abs_of_pos (by positivity),tab_identity] at h
  rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^80),← abs_mul] at ht
  have ht := (abs_add_le _ _).trans ht
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^80),abs_le] at ht
  cases neg <;> simp [sign] at h <;> linarith

end
end Cayley.Projective
end
