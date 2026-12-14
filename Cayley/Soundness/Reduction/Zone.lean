module

public import Cayley.Soundness.Reduction.Quaternion

@[expose] public section

/-!
# Two alignment charts

Choose the chart and the representative in the symmetry orbit together.
The two quaternion bases and their axial translates span complementary
planes. The winning component bounds both planar radii.
-/
namespace Cayley.Projective
open Matrix Real Noperthedron
open scoped Matrix
noncomputable section

def score (j : Bool) (Q : M) := (base j).sq * (1 + trace ((chartB (idx j))ᵀ * Q))
def best (Q : M) := max (score false Q) (score true Q)

theorem le_best (j : Bool) (Q : M) : score j Q ≤ best Q := by
  cases j
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- A choice of base makes the last diagonal entry nonnegative. The
cyclic symmetry then makes the sum of the first two nonnegative. -/
theorem positive_score (Q : M) : ∃ k, 0 < best (Q * gR k) := by
  let j := decide (Q 2 2 < 0)
  let A := (chartB (idx j))ᵀ * Q
  have h : 0 ≤ A 2 2 := by
    by_cases hq : Q 2 2 < 0
    · simp [A,j,hq,idx,chartB,tauR,Matrix.mul_apply,Fin.sum_univ_three]; linarith
    · simpa [A,j,hq,idx,chartB,Matrix.mul_apply,Fin.sum_univ_three] using le_of_not_gt hq
  obtain ⟨k,hk,-⟩ := step_azimuth (A 0 0 + A 1 1) (A 0 1 - A 1 0)
  refine ⟨k,lt_of_lt_of_le ?_ (le_best j _)⟩
  unfold score
  rw [← Matrix.mul_assoc]
  apply mul_pos (base_rep j).1
  change 0 < 1 + trace (A * gR k)
  rw [gR_eq]
  simp [Rz_mat,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three]
  linarith

def pose (j : Bool) (r : V) := (base j).prod (liftR r)
def comp (n q g c : H) := ((n.prod q).prod g).dot c

def Wins (j : Bool) (r n : V) : Prop :=
  ∀ (e : Bool) (k : ℕ) (a : Bool),
    (comp (ray e n) (pose j r) (axial k) (base a))^2 ≤ (ray e n).sq * (base j).sq^2

theorem choose (Q : M) (hQ : Q ∈ SO3) (u v : ℝ)
    (hmax : ∀ (e : Bool) (k : ℕ),
      best ((if e then turn (view u v) else 1) * Q * gR k) ≤ best Q) :
    ∃ j r, Q = Qm (idx j) r ∧ Wins j r (view u v) := by
  have hpos : 0 < best Q := by
    obtain ⟨k,hk⟩ := positive_score Q
    exact hk.trans_le (by simpa using hmax false k)
  obtain ⟨j,hj⟩ : ∃ j, best Q = score j Q := by
    rcases le_total (score false Q) (score true Q) with h|h
    · exact ⟨true,max_eq_right h⟩
    · exact ⟨false,max_eq_left h⟩
  have hB := chartB_mem_SO3 (idx j)
  rw [hj] at hpos
  have ht := pos_of_mul_pos_right hpos (base_rep j).1.le
  obtain ⟨x,y,z,he⟩ := exists_cayleyMatrix_of_trace _ (Submonoid.mul_mem _ (SO3_transpose_mem hB) hQ) ht
  let r : V := ![x,y,z]
  have hqr : Q = Qm (idx j) r := by
    change Q = chartB (idx j) * cayleyMatrix x y z
    rw [← he,← Matrix.mul_assoc,SO3_mul_transpose hB,Matrix.one_mul]
  have hq : Represents (pose j r) Q := hqr.symm ▸ (base_rep j).prod (lift_rep r)
  refine ⟨j,r,hqr,?_⟩
  intro e k a
  have hh := ray_rep e u v
  have ht := (hh.prod hq).prod (axial_rep k)
  have le := (le_best a _).trans (hmax e (2*k))
  rw [hj] at le
  have hl := mul_le_mul_of_nonneg_left le ht.1.le
  unfold score at hl
  rw [ht.score (base_rep a),prod_sq,prod_sq,axial_sq,mul_one,mul_assoc,hq.score (base_rep j)] at hl
  have hd : (pose j r).dot (base j) = (base j).sq := by
    simp only [pose,liftR,Q4.prod,Q4.dot,Q4.sq]; ring
  rw [hd] at hl
  unfold comp
  linarith only [hl]

/-- At a maximum of the absolute first coordinate, both adjacent phases are
bounded by the same value. This forces the second coordinate to be small. -/
theorem phase (x y : ℝ)
    (hp : |x * cos θ₁ + y * sin θ₁| ≤ |x|)
    (hm : |x * cos θ₁ - y * sin θ₁| ≤ |x|) :
    |y| ≤ (11/50) * |x| := by
  have cp : (913/1000 : ℝ) ≤ cos θ₁ := by linarith [cos_θ₁_bounds.1]
  have sp : (2/5 : ℝ) ≤ sin θ₁ := by linarith [sin_θ₁_bounds.1]
  have h1 := mul_le_mul_of_nonneg_left cp (abs_nonneg x)
  have h2 := mul_le_mul_of_nonneg_left sp (abs_nonneg y)
  rw [abs_le] at hp hm
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy <;>
    simp only [abs_of_nonneg, abs_of_nonpos, hx, hy] at * <;> linarith

theorem planar (a b L : ℝ)
    (h : ∀ k : ℕ, (a * cos (k * θ₁) + b * sin (k * θ₁))^2 ≤ L) :
    a^2+b^2 ≤ (1+(11/50)^2)*L := by
  let x (k : ℕ) := a * cos (k * θ₁) + b * sin (k * θ₁)
  let y (k : ℕ) := -a * sin (k * θ₁) + b * cos (k * θ₁)
  have periodic (k : ℕ) : x (k % 15) = x k := by
    have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => a * M 0 0 + b * M 1 0) (gR_mod k)
    rw [gR_eq, gR_eq] at he
    exact he
  obtain ⟨i, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin 15 => |x i|) Finset.univ_nonempty
  let k := i.val + 14
  have best' (n : ℕ) : |x n| ≤ |x (k+1)| := by
    have hm := hmax ⟨n % 15, by omega⟩ (Finset.mem_univ _)
    rw [← periodic n, ← periodic (k+1),show (k+1)%15 = i.val by unfold k; omega]
    exact hm
  have hp := best' (k+2)
  have hm := best' k
  rw [show x (k+2) = x (k+1)*cos θ₁ + y (k+1)*sin θ₁ by
    unfold x y
    rw [show ((k+2 : ℕ) : ℝ)*θ₁ = ↑(k+1 : ℕ)*θ₁ + θ₁ by push_cast; ring,cos_add,sin_add]
    ring] at hp
  rw [show x k = x (k+1)*cos θ₁ - y (k+1)*sin θ₁ by
    unfold x y
    rw [show (k : ℝ)*θ₁ = ↑(k+1 : ℕ)*θ₁ - θ₁ by push_cast; ring,cos_sub,sin_sub]
    ring] at hm
  have hs := pow_le_pow_left₀ (abs_nonneg _) (phase _ _ hp hm) 2
  rw [mul_pow,sq_abs,sq_abs] at hs
  have he : x (k+1)^2 + y (k+1)^2 = a^2+b^2 := by
    unfold x y
    linear_combination (a^2+b^2)*sin_sq_add_cos_sq (↑(k+1 : ℕ)*θ₁)
  have hl : x (k+1)^2 ≤ L := h _
  linarith

def stretch (r : V) : V := ![r 0,r 1,2*r 2]
def radius (j : Bool) : ℝ := if j then 1 else 17/16

theorem Wins.bounds {j r n} (hw : Wins j r n) :
    ∀ i, |stretch r i| ≤ radius j := by
  have bound (a : Bool) :=
    planar ((pose j r).dot (base a)) (((pose j r).prod ⟨0,0,0,1⟩).dot (base a))
      ((base j).sq^2) (by
        intro k
        have h := hw false k a
        simp only [comp,ray,Bool.false_eq_true,↓reduceIte,axial,Q4.prod,Q4.sq,Q4.dot] at h ⊢
        convert h using 1 <;> ring)
  -- In the winning plane the two components are proportional to 1 and -r_z.
  have hz : (r 2)^2 ≤ (11/50 : ℝ)^2 := by
    apply le_of_add_le_add_left (a := (1 : ℝ))
    apply le_of_mul_le_mul_right _ (pow_pos (base_rep j).1 2)
    refine le_trans (le_of_eq ?_) (bound j)
    simp only [pose,liftR,Q4.prod,Q4.dot,Q4.sq]
    ring
  -- The complementary plane controls the squared length of (r_x, r_y).
  have hxy : (r 0)^2 + (r 1)^2 ≤ (radius j)^2 := by
    apply le_of_mul_le_mul_right _ (mul_pos (base_rep j).1 (base_rep (!j)).1)
    refine le_trans (le_of_eq ?_) ((bound (!j)).trans ?_)
    · cases j <;> simp only [pose,liftR,base,asReal,Q4.base,Q4.prod,Q4.sq,Q4.dot,
        Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,Int.cast_zero] <;> ring
    · cases j <;> norm_num [radius,base,asReal,Q4.base,Q4.sq,Q4.dot]
  have hr : 0 ≤ radius j := by cases j <;> norm_num [radius]
  intro i
  apply abs_le_of_sq_le_sq _ hr
  fin_cases i
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans hxy
  · exact (le_add_of_nonneg_left (sq_nonneg _)).trans hxy
  · change (2 * r 2)^2 ≤ (radius j)^2
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hz (sq_nonneg 2)).trans (by cases j <;> norm_num [radius])

def Cover : Prop :=
  ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ j : Bool, ∀ r : V,
    (∀ i, |stretch r i| ≤ radius j) → Wins j r (view u v) →
    Blocked (view u v) (Qm (idx j) r)

/-- Work directly with the viewing row, keeping the original screen basis. -/
theorem not_rupert_of_cover (hc : Cover) : ¬ IsRupert exactVerts := by
  intro h
  obtain ⟨Ro,hRo,Ri,hRi,hpair⟩ := exists_rupPair h
  obtain ⟨R,hR,S,hS,hpair,hx,hy,hz,hw,hrow⟩ := step_wedge hRo hRi hpair
  obtain ⟨u,hu,v,hv,d,_,hn⟩ := view_square _ _ _ hx hy hz hw hrow
  have he : R 2 = d • view u v := by
    rw [← hn]
    ext i
    fin_cases i <;> rfl
  obtain ⟨T,hT,hpair,horb⟩ := step_orbit_for best hR hS hpair
  have hQ : Rᵀ * T ∈ SO3 := Submonoid.mul_mem _ (SO3_transpose_mem hR) hT
  obtain ⟨j,r,hQr,hw⟩ := choose _ hQ u v (by rw [turn_eq hR he]; exact horb)
  obtain ⟨P,hP,a,b,ha,hb,hpa,hpb,hga,hgb⟩ := hc u hu v hv j r hw.bounds hw
  apply two_normals hR hP he ha hb hpa hpb hga hgb
  rw [← hQr, ← Matrix.mul_assoc, SO3_mul_transpose hR, Matrix.one_mul]
  exact hpair

end
end Cayley.Projective

end
