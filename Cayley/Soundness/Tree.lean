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
  chart : b.chart < 2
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

/-- Bisection only needs one geometric argument. If the radius is odd,
first express the very same box at twice the scale. -/
theorem split_cover (b : Box) (hb : Inv b) (d : ℕ) {X : Fin 5 → ℝ} (hx : X ∈ b.pts) :
    ∃ c, (c = (b.split d).1 ∨ c = (b.split d).2) ∧
      c.chart = b.chart ∧ c.face = b.face ∧ Inv c ∧ X ∈ c.pts := by
  -- An out-of-range list update leaves the box unchanged.
  rcases le_or_gt 5 d with hd | hd
  · have hz : b.h.getD d 0 = 0 := by simp [List.getD_eq_getElem?_getD, hb.lenh, hd]
    refine ⟨b, Or.inl ?_, rfl, rfl, hb, hx⟩
    simp only [Box.split, hz, Int.toNat_zero, Nat.zero_mod, ite_true,
      List.set_eq_of_length_le (l := b.c) (by rw [hb.lenc]; omega : b.c.length ≤ d),
      List.set_eq_of_length_le (l := b.h) (by rw [hb.lenh]; omega : b.h.length ≤ d)]
  let D : Fin 5 := ⟨d, hd⟩
  have half (a : Box) (ha : Inv a) (hX : X ∈ a.pts) (r : ℤ) (hr : 2*r = a.h.getD d 0) :
      ∃ z, (z = a.c.getD d 0 - r ∨ z = a.c.getD d 0 + r) ∧
        let c := { a with c := a.c.set d z, h := a.h.set d r }
        Inv c ∧ X ∈ c.pts := by
    have h0 := ha.hpos D
    change 0 ≤ a.h.getD d 0 at h0
    have hp : 0 ≤ r := by omega
    have he : |2 ^ a.K * X D - (a.c.getD d 0 : ℝ)| ≤ ((2*r : ℤ) : ℝ) := hr.symm ▸ hX D
    rw [abs_le, Int.cast_mul, Int.cast_ofNat] at he
    obtain ⟨z, hz, hz'⟩ : ∃ z : ℤ, (z = a.c.getD d 0 - r ∨ z = a.c.getD d 0 + r) ∧
        |2 ^ a.K * X D - z| ≤ (r : ℝ) := by
      rcases le_total (2 ^ a.K * X D) (a.c.getD d 0 : ℝ) with h | h
      · exact ⟨_, .inl rfl, by rw [Int.cast_sub, abs_le]; constructor <;> linarith⟩
      · exact ⟨_, .inr rfl, by rw [Int.cast_add, abs_le]; constructor <;> linarith⟩
    have hm : |z| + |r| ≤ 2 * 2 ^ a.K := by
      have h := ha.mag D
      simp only [D, ← hr, abs_mul, abs_two] at h
      rcases hz with rfl | rfl
      · linarith [abs_sub (a.c.getD d 0) r]
      · linarith [abs_add_le (a.c.getD d 0) r]
    have hc := getD_set_eq a.c d z (by rwa [ha.lenc])
    have hh := getD_set_eq a.h d r (by rwa [ha.lenh])
    refine ⟨z, hz, ⟨ha.chart, ha.face, by simp [ha.lenc], by simp [ha.lenh],
      fun i => ?_, fun i => ?_⟩, fun i => ?_⟩
    all_goals
      by_cases hi : i.val = d
      · obtain rfl : i = D := Fin.ext hi
        simp only [D, hc, hh]
        assumption
      · simp only [getD_set_ne _ _ _ _ hi]
        first | exact ha.hpos i | exact ha.mag i | exact hX i
  unfold Box.split
  dsimp only
  split_ifs with he
  · have h0 : 0 ≤ b.h.getD d 0 := hb.hpos D
    obtain ⟨z, hz, hc⟩ := half b hb hx (b.h.getD d 0 / 2) (by omega)
    rcases hz with rfl | rfl
    · exact ⟨_, .inl rfl, rfl, rfl, hc⟩
    · exact ⟨_, .inr rfl, rfl, rfl, hc⟩
  · let a := { b with K := b.K + 1, c := b.c.map (2 * ·), h := b.h.map (2 * ·) }
    have ha : Inv a := by
      refine ⟨hb.chart, hb.face, by simp [a,hb.lenc], by simp [a,hb.lenh], fun i => ?_, fun i => ?_⟩
      · simp only [a, getD_map2]; have := hb.hpos i; omega
      · simp only [a, getD_map2, abs_mul, abs_two, pow_succ]
        linarith [hb.mag i]
    have hX : X ∈ a.pts := by
      intro i
      simp only [a, getD_map2, pow_succ, Int.cast_mul, Int.cast_ofNat, abs_le]
      constructor <;> linarith [abs_le.mp (hx i)]
    obtain ⟨z, hz, hc⟩ := half a ha hX (b.h.getD d 0) (by simp only [a, getD_map2])
    simp only [a, getD_map2] at hz
    rcases hz with rfl | rfl
    · exact ⟨_, .inl rfl, rfl, rfl, hc⟩
    · exact ⟨_, .inr rfl, rfl, rfl, hc⟩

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

end Cayley

end
