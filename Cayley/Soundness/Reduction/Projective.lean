module

public import Cayley.Soundness.Reduction.Reduced

@[expose] public section

/-!
# A projective view and two separating normals

Only the line of sight matters. We represent its ray by the point on the plane
x + z = 1. This lets the checker treat the view and relative rotation separately.
-/
namespace Cayley.Projective

open Noperthedron Matrix
open scoped Matrix

noncomputable section

abbrev V := Fin 3 → ℝ
abbrev M := Matrix (Fin 3) (Fin 3) ℝ

/-- The parameter square maps onto the viewing wedge, with one edge at the pole. -/
def view (u v : ℝ) : V := ![u, 57 / 128 * u * v, 1 - u]

theorem view_square (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hw : y ≤ 57 / 128 * x) (h : x^2 + y^2 + z^2 = 1) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      ∃ d : ℝ, 0 < d ∧ ![x,y,z] = d • view u v := by
  rcases hx.eq_or_lt with h0 | hpos
  · subst x
    have : y = 0 := by linarith
    subst y
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, z, ?_, ?_⟩
    · nlinarith
    · ext i
      fin_cases i <;> simp [view]
  have hd : 0 < x + z := by positivity
  have he : 0 < 57 / 128 * x := by positivity
  refine ⟨x / (x+z), ⟨by positivity, (div_le_one hd).2 (by linarith)⟩,
    y / (57 / 128 * x), ⟨by positivity, (div_le_one he).2 hw⟩, x+z, hd, ?_⟩
  ext i
  fin_cases i <;> simp [view] <;> field_simp
  ring

/-- Express a supporting functional orthogonal to the view in screen coordinates. -/
theorem screen_score {R : M} (hR : R ∈ SO3) (w x : V) (hw : R 2 ⬝ᵥ w = 0) :
    lin ((R *ᵥ w) 0) ((R *ᵥ w) 1) (R *ᵥ x) = w ⬝ᵥ x := by
  have hz : (R *ᵥ w) 2 = 0 := hw
  calc
    _ = (R *ᵥ w) ⬝ᵥ (R *ᵥ x) := by simp [lin, dotProduct, Fin.sum_univ_three, hz]
    _ = _ := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, SO3_transpose_mul hR, one_mulVec]

/-- Both supporting halfspaces contain P. Their normals straddle the screen, so
a positive combination of the normals gives a separating direction on the screen. -/
theorem two_normals {R Q : M} (hR : R ∈ SO3) {S : ℝ³} (hS : S ∈ exactHull)
    {n a b : V} {d : ℝ} (hn : R 2 = d • n)
    (ha : 0 < n ⬝ᵥ a) (hb : n ⬝ᵥ b < 0)
    (hpa : 0 < a ⬝ᵥ (Q *ᵥ S.ofLp)) (hpb : 0 < b ⬝ᵥ (Q *ᵥ S.ofLp))
    (hga : ∀ T : VertexIndex, a ⬝ᵥ (exactVertex T).ofLp ≤ a ⬝ᵥ (Q *ᵥ S.ofLp))
    (hgb : ∀ T : VertexIndex, b ⬝ᵥ (exactVertex T).ofLp ≤ b ⬝ᵥ (Q *ᵥ S.ofLp)) :
    ¬ RupPair R (R * Q) := by
  let w := (-(n ⬝ᵥ b)) • a + (n ⬝ᵥ a) • b
  have hw : R 2 ⬝ᵥ w = 0 := by
    rw [hn, smul_dotProduct]
    simp only [w, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  have hp : 0 < w ⬝ᵥ (Q *ᵥ S.ofLp) := by
    simp only [w, add_dotProduct, smul_dotProduct, smul_eq_mul]
    exact add_pos (mul_pos (neg_pos.mpr hb) hpa) (mul_pos ha hpb)
  refine not_rupPair_of_sep R (R * Q) S hS ((R *ᵥ w) 0) ((R *ᵥ w) 1) ?_ ?_
  · by_contra! h
    rw [← screen_score hR w _ hw] at hp
    simp [lin, h.1, h.2] at hp
  · intro T
    rw [← mulVec_mulVec, screen_score hR w _ hw, screen_score hR w _ hw]
    simp only [w, add_dotProduct, smul_dotProduct, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hga T) (neg_nonneg.mpr hb.le))
      (mul_le_mul_of_nonneg_left (hgb T) ha.le)

/-- A half-turn about a ray, in homogeneous coordinates. -/
def turn (n : V) : M :=
  Matrix.of fun i j => (2 * n i * n j - (n ⬝ᵥ n) * (1 : M) i j) / (n ⬝ᵥ n)

theorem turn_eq {R : M} (hR : R ∈ SO3) {n : V} {d : ℝ} (hn : R 2 = d • n) :
    turn n = Rᵀ * ZR * R := by
  have hunit : R 2 ⬝ᵥ R 2 = 1 := by
    have h := congrFun (congrFun (SO3_mul_transpose hR) 2) 2
    simpa [Matrix.mul_apply, dotProduct] using h
  rw [hn, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq] at hunit
  have hne : n ⬝ᵥ n ≠ 0 := right_ne_zero_of_mul_eq_one hunit
  ext i j
  have hor := congrFun (congrFun (SO3_transpose_mul hR) i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at hor
  have hi : R 2 i = d * n i := congrFun hn i
  have hj : R 2 j = d * n j := congrFun hn j
  have ht : (Rᵀ * ZR * R) i j = 2 * R 2 i * R 2 j - (1 : M) i j := by
    rw [← hor]
    simp [ZR, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  rw [ht, hi, hj, turn, Matrix.of_apply, div_eq_iff hne]
  linear_combination -2 * n i * n j * hunit

/-- The two normals share one point of the inner hull. The support conditions
depend only on Q and the signs depend only on n. -/
def Blocked (n : V) (Q : M) : Prop :=
  ∃ S ∈ exactHull, ∃ a b : V, 0 < n ⬝ᵥ a ∧ n ⬝ᵥ b < 0 ∧
    0 < a ⬝ᵥ (Q *ᵥ S.ofLp) ∧ 0 < b ⬝ᵥ (Q *ᵥ S.ofLp) ∧
    (∀ T : VertexIndex, a ⬝ᵥ (exactVertex T).ofLp ≤ a ⬝ᵥ (Q *ᵥ S.ofLp)) ∧
    (∀ T : VertexIndex, b ⬝ᵥ (exactVertex T).ofLp ≤ b ⬝ᵥ (Q *ᵥ S.ofLp))

/-- The statement to be certified on the projective boxes. -/
def Cover : Prop :=
  ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ j : ℕ, j < 5 → ∀ r : V,
    (∀ i, |r i| ≤ if j = 4 then 2 else 1) →
    (∀ k < 5, Matrix.trace ((chartB k)ᵀ * Qm j r) ≤ Matrix.trace ((chartB j)ᵀ * Qm j r)) →
    turn (view u v) ∈ SO3 →
    (∀ (e : Bool) (k : ℕ),
      Fsc ((if e then turn (view u v) else 1) * Qm j r * gR k) ≤ Fsc (Qm j r)) →
    Blocked (view u v) (Qm j r)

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
  obtain ⟨T,hT,hpair,horb⟩ := step_orbit_for hR hS hpair
  have hQ : Rᵀ * T ∈ SO3 := Submonoid.mul_mem _ (SO3_transpose_mem hR) hT
  obtain ⟨j,hj,r,hQr,hch,hrb⟩ := step_chart _ hQ
  rw [hQr] at horb hch
  have hturn := turn_eq hR he
  obtain ⟨P,hP,a,b,ha,hb,hpa,hpb,hga,hgb⟩ := hc u hu v hv j hj r hrb hch (by
    rw [hturn]
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (SO3_transpose_mem hR) ZR_mem_SO3) hR)
    (by rw [hturn]; exact horb)
  apply two_normals hR hP he ha hb hpa hpb hga hgb
  rw [← hQr, ← Matrix.mul_assoc, SO3_mul_transpose hR, Matrix.one_mul]
  exact hpair

end
end Cayley.Projective

end
