module

public import Cayley.Soundness.Leaf.Semantics

@[expose] public section

/-!
# Soundness of the kernel tree walk

A checked tree excludes every reduced Rupert pose from its box.
-/

namespace Cayley

open scoped Matrix

open Cayley.Checker Noperthedron

/-- The invariants of the boxes produced by the walk. -/
structure Inv (b : Box) : Prop where
  chart : b.chart < 5
  face : b.face < 6
  lenc : b.c.length = 5
  lenh : b.h.length = 5
  hpos : ∀ i : Fin 5, 0 ≤ b.h.getD i 0
  mag : ∀ i : Fin 5, |b.c.getD i 0| + |b.h.getD i 0| ≤ 2 * 2 ^ b.K

/-! ## Splitting -/

theorem getD_set_eq (l : List ℤ) (d : ℕ) (x : ℤ) (hd : d < l.length) : (l.set d x).getD d 0 = x := by
  simp [List.getD_eq_getElem?_getD, hd]

theorem getD_set_ne (l : List ℤ) (d i : ℕ) (x : ℤ) (h : i ≠ d) : (l.set d x).getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, Ne.symm h]

theorem getD_map2 (l : List ℤ) (i : ℕ) : (l.map (2 * ·)).getD i 0 = 2 * l.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp

theorem split_fst (b : Box) (d : ℕ) : (b.split d).1.chart = b.chart ∧ (b.split d).1.face = b.face := by
  unfold Box.split; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
theorem split_snd (b : Box) (d : ℕ) : (b.split d).2.chart = b.chart ∧ (b.split d).2.face = b.face := by
  unfold Box.split; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩

theorem split_inv (b : Box) (hb : Inv b) (d : ℕ) (hd : d < 5) :
    Inv (b.split d).1 ∧ Inv (b.split d).2 := by
  have h0 := hb.hpos ⟨d, hd⟩
  have m0 := hb.mag ⟨d, hd⟩
  simp only at h0 m0
  have hlc : d < b.c.length := by rw [hb.lenc]; exact hd
  have hlh : d < b.h.length := by rw [hb.lenh]; exact hd
  have hK : (2 : ℤ) * 2 ^ (b.K + 1) = 2 * (2 * 2 ^ b.K) := by ring
  unfold Box.split; dsimp only
  split_ifs with he
  · have hh : 0 ≤ b.h.getD d 0 / 2 := Int.ediv_nonneg h0 (by norm_num)
    have h2 : 2 * (b.h.getD d 0 / 2) = b.h.getD d 0 := by omega
    have a1 := abs_sub (b.c.getD d 0) (b.h.getD d 0 / 2)
    have a2 := abs_add_le (b.c.getD d 0) (b.h.getD d 0 / 2)
    rw [abs_of_nonneg hh] at a1 a2
    rw [abs_of_nonneg h0] at m0
    refine ⟨⟨hb.chart, hb.face, by simp [hb.lenc], by simp [hb.lenh], fun i => ?_, fun i => ?_⟩,
      ⟨hb.chart, hb.face, by simp [hb.lenc], by simp [hb.lenh], fun i => ?_, fun i => ?_⟩⟩ <;>
    by_cases hi : (i : ℕ) = d
    · rw [hi, getD_set_eq _ _ _ hlh]; exact hh
    · rw [getD_set_ne _ _ _ _ hi]; exact hb.hpos i
    · rw [hi, getD_set_eq _ _ _ hlh, getD_set_eq _ _ _ hlc, abs_of_nonneg hh]; linarith
    · rw [getD_set_ne _ _ _ _ hi, getD_set_ne _ _ _ _ hi]; exact hb.mag i
    · rw [hi, getD_set_eq _ _ _ hlh]; exact hh
    · rw [getD_set_ne _ _ _ _ hi]; exact hb.hpos i
    · rw [hi, getD_set_eq _ _ _ hlh, getD_set_eq _ _ _ hlc, abs_of_nonneg hh]; linarith
    · rw [getD_set_ne _ _ _ _ hi, getD_set_ne _ _ _ _ hi]; exact hb.mag i
  · have a1 := abs_sub (2 * b.c.getD d 0) (b.h.getD d 0)
    have a2 := abs_add_le (2 * b.c.getD d 0) (b.h.getD d 0)
    rw [abs_mul, abs_two] at a1 a2
    refine ⟨⟨hb.chart, hb.face, by simp [hb.lenc], by simp [hb.lenh], fun i => ?_, fun i => ?_⟩,
      ⟨hb.chart, hb.face, by simp [hb.lenc], by simp [hb.lenh], fun i => ?_, fun i => ?_⟩⟩ <;>
    by_cases hi : (i : ℕ) = d
    · rw [hi, getD_set_eq _ _ _ (by simp [hb.lenh]; exact hd)]; exact h0
    · rw [getD_set_ne _ _ _ _ hi, getD_map2]; have := hb.hpos i; omega
    · rw [hi, getD_set_eq _ _ _ (by simp [hb.lenc]; exact hd),
        getD_set_eq _ _ _ (by simp [hb.lenh]; exact hd), hK]; linarith
    · rw [getD_set_ne _ _ _ _ hi, getD_set_ne _ _ _ _ hi, getD_map2, getD_map2, abs_mul, abs_mul,
        abs_two, hK]; linarith [hb.mag i]
    · rw [hi, getD_set_eq _ _ _ (by simp [hb.lenh]; exact hd)]; exact h0
    · rw [getD_set_ne _ _ _ _ hi, getD_map2]; have := hb.hpos i; omega
    · rw [hi, getD_set_eq _ _ _ (by simp [hb.lenc]; exact hd),
        getD_set_eq _ _ _ (by simp [hb.lenh]; exact hd), hK]; linarith
    · rw [getD_set_ne _ _ _ _ hi, getD_set_ne _ _ _ _ hi, getD_map2, getD_map2, abs_mul, abs_mul,
        abs_two, hK]; linarith [hb.mag i]

/-- Every point of a box is a point of one of its two halves. -/
theorem split_cover (b : Box) (hb : Inv b) (d : ℕ) (hd : d < 5) {X : Fin 5 → ℝ}
    (hX : X ∈ b.pts) : X ∈ (b.split d).1.pts ∨ X ∈ (b.split d).2.pts := by
  set D : Fin 5 := ⟨d, hd⟩
  have hlc : d < b.c.length := by rw [hb.lenc]; exact hd
  have hlh : d < b.h.length := by rw [hb.lenh]; exact hd
  have hlc2 : d < (b.c.map (2 * ·)).length := by simp [hb.lenc]; exact hd
  have hlh2 : d < (b.h.map (2 * ·)).length := by simp [hb.lenh]; exact hd
  have hD : |2 ^ b.K * X D - (b.c.getD d 0 : ℝ)| ≤ (b.h.getD d 0 : ℝ) := hX D
  rw [abs_le] at hD
  -- membership in a half: the coordinates other than `d`, and coordinate `d`
  have key : ∀ b' : Box,
      (∀ i : Fin 5, (i : ℕ) ≠ d → |2 ^ b'.K * X i - (b'.c.getD i 0 : ℝ)| ≤ (b'.h.getD i 0 : ℝ)) →
      |2 ^ b'.K * X D - (b'.c.getD d 0 : ℝ)| ≤ (b'.h.getD d 0 : ℝ) → X ∈ b'.pts := by
    intro b' h1 h2 i
    by_cases hi : (i : ℕ) = d
    · obtain rfl : i = D := Fin.ext hi
      exact h2
    · exact h1 i hi
  by_cases hneg : 2 ^ b.K * X D ≤ (b.c.getD d 0 : ℝ)
  all_goals
    unfold Box.split; dsimp only
    split_ifs with he
    · have h2 : ((b.h.getD d 0 / 2 : ℤ) : ℝ) * 2 = b.h.getD d 0 := by
        have : b.h.getD d 0 % 2 = 0 := by have := hb.hpos D; simp only [D] at this; omega
        exact_mod_cast Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero this)
      first
        | left
          refine key _ (fun i hi => ?_) ?_
          · simp only [getD_set_ne _ _ _ _ hi]; exact hX i
          · simp only [getD_set_eq _ _ _ hlc, getD_set_eq _ _ _ hlh]
            push_cast; rw [abs_le]; constructor <;> linarith
        | right
          refine key _ (fun i hi => ?_) ?_
          · simp only [getD_set_ne _ _ _ _ hi]; exact hX i
          · simp only [getD_set_eq _ _ _ hlc, getD_set_eq _ _ _ hlh]
            push_cast; rw [abs_le]; constructor <;> linarith
    · first
        | left
          refine key _ (fun i hi => ?_) ?_
          · simp only [getD_set_ne _ _ _ _ hi, getD_map2]
            have := abs_le.1 (hX i)
            push_cast; rw [pow_succ, abs_le]; constructor <;> linarith
          · simp only [getD_set_eq _ _ _ hlc2, getD_set_eq _ _ _ hlh2]
            push_cast; rw [pow_succ, abs_le]; constructor <;> linarith
        | right
          refine key _ (fun i hi => ?_) ?_
          · simp only [getD_set_ne _ _ _ _ hi, getD_map2]
            have := abs_le.1 (hX i)
            push_cast; rw [pow_succ, abs_le]; constructor <;> linarith
          · simp only [getD_set_eq _ _ _ hlc2, getD_set_eq _ _ _ hlh2]
            push_cast; rw [pow_succ, abs_le]; constructor <;> linarith

theorem split_big (b : Box) (hb : Inv b) (d : ℕ) (hd : 5 ≤ d) :
    (b.split d).1 = b ∧ (b.split d).2 = b := by
  have hh : b.h.getD d 0 = 0 := by
    simp [List.getD_eq_getElem?_getD, hb.lenh, hd]
  have hc : ∀ x : ℤ, b.c.set d x = b.c := fun x => List.set_eq_of_length_le (by rw [hb.lenc]; exact hd)
  have hh' : ∀ x : ℤ, b.h.set d x = b.h := fun x => List.set_eq_of_length_le (by rw [hb.lenh]; exact hd)
  unfold Box.split; dsimp only
  rw [hh]
  simp [hc, hh']

/-- Every vector with `|rᵢ| ≤ R` is `ρ c` for `c` on a face of the unit cube. -/
theorem exists_face (r : Fin 3 → ℝ) (R : ℝ) (hR : ∀ i, |r i| ≤ R) :
    ∃ face < 6, ∃ ρ s0 s1 : ℝ, 0 ≤ ρ ∧ ρ ≤ R ∧ |s0| ≤ 1 ∧ |s1| ≤ 1 ∧
      ρ • faceR face s0 s1 = r := by
  by_cases hz : r = 0
  · refine ⟨0, by norm_num, 0, 0, 0, le_rfl, le_trans (abs_nonneg _) (hR 0), by simp, by simp, ?_⟩
    rw [hz, zero_smul]
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun i => |r i|) Finset.univ_nonempty
  have hmax : ∀ i, |r i| ≤ |r a| := fun i => ha i (Finset.mem_univ _)
  have hpos : 0 < |r a| := by
    by_contra hle
    push Not at hle
    apply hz
    funext i
    have : |r i| = 0 := le_antisymm (le_trans (hmax i) hle) (abs_nonneg _)
    simpa using this
  -- Normalize once. The two free coordinates follow the maximal one cyclically.
  let c (i : Fin 3) := r i / |r a|
  have hc (i) : |c i| ≤ 1 := by
    unfold c
    rw [abs_div, abs_abs, div_le_one hpos]
    exact hmax i
  have hsign : c a = 1 ∨ c a = -1 := by
    have h : |c a| = 1 := by
      unfold c
      rw [abs_div, abs_abs, div_self hpos.ne']
    exact eq_or_eq_neg_of_abs_eq h
  suffices ∃ f < 6, faceR f (c (a + 1)) (c (a + 2)) = c by
    obtain ⟨f, hf, he⟩ := this
    refine ⟨f, hf, |r a|, _, _, hpos.le, hR a, hc (a + 1), hc (a + 2), ?_⟩
    rw [he]
    funext i
    exact mul_div_cancel₀ (r i) hpos.ne'
  rcases hsign with hs | hs
  · refine ⟨2 * a.val, by omega, ?_⟩
    fin_cases a <;> funext i <;> fin_cases i <;> first | rfl | exact hs.symm
  · refine ⟨2 * a.val + 1, by omega, ?_⟩
    fin_cases a <;> funext i <;> fin_cases i <;> first | rfl | exact hs.symm

/-! ## The root boxes -/

theorem rootBox_chart (i : ℕ) :
    (rootBox i).chart = (if i < 3 then i + 1 else if i < 9 then 0 else 4) ∧
      (rootBox i).face = (if i < 3 then 0 else if i < 9 then i - 3 else i - 9) := by
  simp only [rootBox]; split_ifs <;> exact ⟨rfl, rfl⟩

end Cayley

end
