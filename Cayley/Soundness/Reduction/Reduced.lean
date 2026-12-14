module

public import Cayley.Soundness.Reduction.Pose
public import Cayley.Soundness.Tables.Trig

@[expose] public section

/-!
# Symmetry reduction

Restrict the viewing row to a wedge and maximize a score on the remaining finite orbit.
-/

namespace Cayley

open Noperthedron Real
open scoped Matrix

/-! ## Step A: the outer view -/

theorem step_flip {Ro Ri : Matrix (Fin 3) (Fin 3) ℝ}
    (hRo : Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRi : Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (h : RupPair Ro Ri) :
    ∃ Ro' ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ Ri' ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      RupPair Ro' Ri' ∧ 0 ≤ Ro' 2 2 := by
  by_cases hz : 0 ≤ Ro 2 2
  · exact ⟨Ro, hRo, Ri, hRi, h, hz⟩
  · refine ⟨RxPi * Ro, Submonoid.mul_mem _ RxPi_mem_SO3 hRo, RxPi * Ri,
      Submonoid.mul_mem _ RxPi_mem_SO3 hRi, rupPair_RxPi h, ?_⟩
    simp [RxPi, Matrix.mul_apply, Fin.sum_univ_three]
    linarith

theorem gR_eq (k : ℕ) : gR k = Rz_mat (k * θ₁) := by
  unfold gR θ₁; congr 1; ring

theorem mul_gR_row2 (R : Matrix (Fin 3) (Fin 3) ℝ) (k : ℕ) :
    (R * gR k) 2 0 = R 2 0 * cos (k * θ₁) + R 2 1 * sin (k * θ₁) ∧
    (R * gR k) 2 1 = - R 2 0 * sin (k * θ₁) + R 2 1 * cos (k * θ₁) ∧
    (R * gR k) 2 2 = R 2 2 := by
  rw [gR_eq]
  simp [Rz_mat, Matrix.mul_apply, Fin.sum_univ_three]

theorem step_azimuth (a b : ℝ) :
    ∃ k : ℕ, 0 ≤ a * cos (k * θ₁) + b * sin (k * θ₁) ∧
      0 ≤ -a * sin (k * θ₁) + b * cos (k * θ₁) ∧
      -a * sin (k * θ₁) + b * cos (k * θ₁) ≤ 57 / 128 * (a * cos (k * θ₁) + b * sin (k * θ₁)) := by
  -- Choose the adjacent pair of rays with greatest total projection.
  -- The comparisons with its two neighbours put the view between the rays.
  let x (k : ℕ) := a * cos (k * θ₁) + b * sin (k * θ₁)
  let y (k : ℕ) := -a * sin (k * θ₁) + b * cos (k * θ₁)
  have periodic (k : ℕ) : x (k % 15) = x k := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => a * M 0 0 + b * M 1 0) (gR_mod k)
    rw [gR_eq, gR_eq] at h
    exact h
  obtain ⟨i, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin 15 => x i + x (i.val + 1)) Finset.univ_nonempty
  have best (n : ℕ) : x n + x (n + 1) ≤ x i + x (i.val + 1) := by
    have h := hmax ⟨n % 15, by omega⟩ (Finset.mem_univ _)
    change x (n % 15) + x (n % 15 + 1) ≤ _ at h
    rwa [periodic, ← periodic (n % 15 + 1), Nat.mod_add_mod, periodic] at h
  have diff (k : ℕ) : x (k + 2) - x k = 2 * sin θ₁ * y (k + 1) := by
    unfold x y
    rw [show ((k + 2 : ℕ) : ℝ) * θ₁ = (↑(k + 1 : ℕ) * θ₁) + θ₁ by push_cast; ring,
        show (k : ℝ) * θ₁ = (↑(k + 1 : ℕ) * θ₁) - θ₁ by push_cast; ring,
        cos_add, sin_add, cos_sub, sin_sub]
    ring
  have hs : 0 < sin θ₁ := by linarith [sin_θ₁_bounds.1]
  have hc := cos_θ₁_pos
  let k := i.val + 15
  have hk : x k + x (k + 1) = x i + x (i.val + 1) := by
    unfold k
    rw [← periodic (i.val + 15), Nat.add_mod_right, periodic,
      show i.val + 15 + 1 = i.val + 1 + 15 by omega, ← periodic (i.val + 1 + 15),
      Nat.add_mod_right, periodic]
  have hy : 0 ≤ y k := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 2 * sin θ₁ by positivity)
    rw [← diff (i.val + 14)]
    linarith only [best (i.val + 14), hk]
  have hnext : y k * cos θ₁ ≤ x k * sin θ₁ := by
    have h : y (k + 1) ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ (show 0 < 2 * sin θ₁ by positivity)
      rw [← diff]
      linarith only [best (k + 1), hk]
    simp only [y, Nat.cast_add, Nat.cast_one, add_mul, one_mul, sin_add, cos_add] at h
    unfold x y
    linarith only [h]
  have hx : 0 ≤ x k := nonneg_of_mul_nonneg_left ((mul_nonneg hy hc.le).trans hnext) hs
  exact ⟨k, hx, hy, le_of_mul_le_mul_right
    (hnext.trans (by linarith only [mul_le_mul_of_nonneg_left sin_θ₁_le_wedge hx])) hc⟩
/-- The wedge restriction uses only the viewing row of the outer rotation. -/
theorem step_wedge {Ro Ri : Matrix (Fin 3) (Fin 3) ℝ}
    (hRo : Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRi : Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (h : RupPair Ro Ri) :
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ S ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      RupPair R S ∧ 0 ≤ R 2 0 ∧ 0 ≤ R 2 1 ∧ 0 ≤ R 2 2 ∧ R 2 1 ≤ 57/128 * R 2 0 ∧
      R 2 0 ^ 2 + R 2 1 ^ 2 + R 2 2 ^ 2 = 1 := by
  obtain ⟨Ro1, hRo1, Ri1, hRi1, h1, hz⟩ := step_flip hRo hRi h
  obtain ⟨k, hk0, hk1, hk2⟩ := step_azimuth (Ro1 2 0) (Ro1 2 1)
  set Ro2 := Ro1 * gR k
  have hRo2 : Ro2 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ hRo1 (gR_mem_SO3 k)
  have h2 : RupPair Ro2 Ri1 := rupPair_outer_gR k h1
  obtain ⟨e0, e1, e2⟩ := mul_gR_row2 Ro1 k
  set a := Ro2 2 0
  set b := Ro2 2 1
  set c := Ro2 2 2
  have ha : 0 ≤ a := by simp only [a, Ro2]; rw [e0]; exact hk0
  have hb : 0 ≤ b := by simp only [b, Ro2]; rw [e1]; exact hk1
  have hab : b ≤ 57 / 128 * a := by simp only [a, b, Ro2]; rw [e0, e1]; exact hk2
  have hc : 0 ≤ c := by simp only [c, Ro2]; rw [e2]; exact hz
  have hunit : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
    have := congrFun (congrFun (SO3_mul_transpose hRo2) 2) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply] at this
    simp only [a, b, c]; nlinarith
  exact ⟨Ro2,hRo2,Ri1,hRi1,h2,ha,hb,hc,hab,hunit⟩

/-! ## Step B: the relative rotation's orbit -/

theorem ZR_mul_self : ZR * ZR = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ZR, Matrix.mul_apply, Fin.sum_univ_three]

/-- The half-turn about the viewing ray, expressed in object coordinates. -/
noncomputable def halfPower (s : Matrix (Fin 3) (Fin 3) ℝ) (e : Bool) :=
  if e then sᵀ * ZR * s else 1

theorem halfPower_mul {s : Matrix (Fin 3) (Fin 3) ℝ}
    (hs : s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (e e' : Bool) :
    halfPower s e' * halfPower s e = halfPower s (xor e e') := by
  cases e <;> cases e' <;> simp [halfPower]
  calc sᵀ * ZR * s * (sᵀ * ZR * s)
      = sᵀ * ZR * (s * sᵀ) * ZR * s := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [SO3_mul_transpose hs, Matrix.mul_one, Matrix.mul_assoc sᵀ, ZR_mul_self,
          Matrix.mul_one, SO3_transpose_mul hs]

/-- Choose the best orbit representative without fixing a coordinate system on the screen. -/
theorem step_orbit_for (score : Matrix (Fin 3) (Fin 3) ℝ → ℝ) {s Ri : Matrix (Fin 3) (Fin 3) ℝ}
    (hs : s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRi : Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (h : RupPair s Ri) :
    ∃ Ri' ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, RupPair s Ri' ∧
      ∀ (e : Bool) (k : ℕ), score (halfPower s e * (sᵀ * Ri') * gR k) ≤ score (sᵀ * Ri') := by
  set Q := sᵀ * Ri
  obtain ⟨⟨e0, k0⟩, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun ek : Bool × Fin 15 => score (halfPower s ek.1 * Q * gR ek.2)) Finset.univ_nonempty
  set Ri' := (if e0 then ZR else 1) * Ri * gR k0
  have hS := SO3_mul_transpose hs
  have hQ' : sᵀ * Ri' = halfPower s e0 * Q * gR k0 := by
    cases e0
    · simp [Ri', halfPower, Q, Matrix.mul_assoc]
    · simp only [Ri', halfPower, Q, ite_true]
      calc sᵀ * (ZR * Ri * gR k0) = sᵀ * ZR * (s * sᵀ) * Ri * gR k0 := by
            rw [hS]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
  refine ⟨Ri', ?_, ?_, ?_⟩
  · refine Submonoid.mul_mem _ (Submonoid.mul_mem _ ?_ hRi) (gR_mem_SO3 _)
    cases e0
    · exact Submonoid.one_mem _
    · exact ZR_mem_SO3
  · have h1 : RupPair s ((if e0 then ZR else 1) * Ri) := by
      cases e0
      · simpa using h
      · simpa using rupPair_inner_ZR h
    exact rupPair_inner_gR _ h1
  · intro e k
    rw [hQ']
    have := hmax ⟨xor e0 e, ⟨(k0.val + k) % 15, Nat.mod_lt _ (by norm_num)⟩⟩ (Finset.mem_univ _)
    simp only at this
    calc score (halfPower s e * (halfPower s e0 * Q * gR k0) * gR k)
        = score (halfPower s (xor e0 e) * Q * gR ((k0.val + k) % 15)) := by
          rw [gR_mod, ← gR_mul, ← halfPower_mul hs]; simp only [Matrix.mul_assoc]
      _ ≤ _ := this

end Cayley

end
