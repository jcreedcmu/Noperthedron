module

public import Cayley.Soundness.Tree
public import Cayley.Soundness.Reduction.Projective

@[expose] public section

namespace Cayley.Projective
open Cayley.Checker Noperthedron
open scoped Matrix

structure Admissible (n : V) (j : ℕ) (Q : M) : Prop where
  chart : ∀ k < 5, Matrix.trace ((chartB k)ᵀ * Q) ≤ Matrix.trace ((chartB j)ᵀ * Q)
  rotation : turn n ∈ SO3
  orbit : ∀ (e : Bool) (k : ℕ), Fsc ((if e then turn n else 1) * Q * gR k) ≤ Fsc Q

structure PointOK (j f : ℕ) (X : Fin 5 → ℝ) : Prop where
  u : X 0 ∈ Set.Icc (0 : ℝ) 1
  v : X 1 ∈ Set.Icc (0 : ℝ) 1
  first : |X 2| ≤ 1
  second : |X 3| ≤ 1
  radial : if j = 0 ∨ j = 4 then 0 ≤ X 4 ∧ X 4 ≤ (if j = 4 then 2 else 1) else |X 4| ≤ 1
  admissible : Admissible (view (X 0) (X 1)) j (Qm j (rOf (kblow j) f X))

def Excluded (b : Box) : Prop :=
  ∀ X ∈ b.pts, PointOK b.chart b.face X →
    Blocked (view (X 0) (X 1)) (Qm b.chart (rOf (kblow b.chart) b.face X))

/-- Soundness predicates for the two leaf types. -/
def DomainSound : Prop :=
  ∀ b : Box, Inv b → ∀ c, domain b c = true →
    ∀ X ∈ b.pts, ¬ PointOK b.chart b.face X

def GapSound : Prop :=
  ∀ b : Box, Inv b → ∀ i j k a d, gap b i j k a d = true → Excluded b

theorem tree_sound (hd : DomainSound) (hg : GapSound) (t : Checker.Tree)
    (b : Box) (hb : Inv b) (h : checkTree b t = true) : Excluded b := by
  induction t generalizing b with
  | dom code =>
    exact fun X hx hp => False.elim (hd b hb code h X hx hp)
  | witness i j k a d => exact hg b hb i j k a d h
  | split d l r ihl ihr =>
    simp only [checkTree, Bool.and_eq_true] at h
    have left := fun inv => ihl _ inv h.1
    have right := fun inv => ihr _ inv h.2
    rcases Nat.lt_or_ge d 5 with hd | hd
    · obtain ⟨hl, hr⟩ := split_inv b hb d hd
      intro X hX
      rcases split_cover b hb d hd hX with hx | hx
      · simpa only [(split_fst b d).1, (split_fst b d).2] using left hl X hx
      · simpa only [(split_snd b d).1, (split_snd b d).2] using right hr X hx
    · rw [(split_big b hb d hd).1] at left
      exact left hb

theorem root_inv (i : ℕ) (hi : i < 15) : Inv (rootBox i) := by
  unfold rootBox
  split_ifs <;> refine ⟨?_, ?_, rfl, rfl, ?_, ?_⟩
  all_goals first | (dsimp only; omega) | (intro k; fin_cases k <;> dsimp only <;> decide)

theorem mem_root (i : ℕ) (X : Fin 5 → ℝ) (hu : X 0 ∈ Set.Icc (0 : ℝ) 1)
    (hv : X 1 ∈ Set.Icc (0 : ℝ) 1) (h2 : |X 2| ≤ 1) (h3 : |X 3| ≤ 1)
    (h4 : if i < 3 then |X 4| ≤ 1 else 0 ≤ X 4 ∧ X 4 ≤ (if i < 9 then 1 else 2)) :
    X ∈ (rootBox i).pts := by
  rw [abs_le] at h2 h3
  obtain ⟨_, _⟩ := hu
  obtain ⟨_, _⟩ := hv
  intro k
  rw [abs_le]
  unfold rootBox
  split_ifs at * <;> (try rw [abs_le] at h4) <;> fin_cases k <;>
    simp <;> constructor <;> linarith

theorem sufficient (hd : DomainSound) (hg : GapSound) (roots : ∀ i : Fin 15, Certified (rootBox i)) :
    ¬ IsRupert exactVerts := by
  have covered (i : ℕ) (hi : i < 15) : Excluded (rootBox i) := by
    obtain ⟨t,h⟩ := roots ⟨i,hi⟩
    exact tree_sound hd hg t _ (root_inv i hi) h
  apply not_rupert_of_cover
  intro u hu v hv j hj r hrb hch hturn horb
  have hadm : Admissible (view u v) j (Qm j r) := ⟨hch,hturn,horb⟩
  by_cases hj04 : j = 0 ∨ j = 4
  · obtain ⟨f, hf, ρ, s0, s1, hρ0, hρR, hs0, hs1, hr⟩ := exists_face r _ hrb
    have hkb : kblow j = true := by rcases hj04 with rfl | rfl <;> rfl
    let i := (if j = 4 then 9 else 3) + f
    have hi3 : ¬ i < 3 := by unfold i; split <;> omega
    have hi9 : i < 9 ↔ j ≠ 4 := by unfold i; split <;> omega
    have hc : (rootBox i).chart = j := by
      rw [(rootBox_chart i).1, ite_eq_right hi3]
      split <;> omega
    have hf' : (rootBox i).face = f := by
      rw [(rootBox_chart i).2, ite_eq_right hi3]
      unfold i
      split_ifs <;> omega
    let X : Fin 5 → ℝ := ![u,v,s0,s1,ρ]
    have hm := mem_root i X hu hv hs0 hs1 (by simpa [X,hi3,hi9,ite_not] using And.intro hρ0 hρR)
    have hh := covered i (by unfold i; split <;> omega) X hm
    simp only [hc,hf',rOf,hkb,ite_true,X,Matrix.cons_val,hr] at hh
    refine hh ⟨hu,hv,hs0,hs1,?_,?_⟩
    · rw [ite_eq_left hj04]
      exact ⟨hρ0,hρR⟩
    · simpa only [rOf,hkb,ite_true,X,Matrix.cons_val,hr] using hadm
  · push Not at hj04
    have hi : j - 1 < 3 := by omega
    have hkb : kblow j = false := by simp [kblow,hj04.1,hj04.2]
    have hr1 : ∀ k, |r k| ≤ 1 := fun k => by have := hrb k; simpa [hj04.2] using this
    have hjc : (rootBox (j - 1)).chart = j := by
      rw [(rootBox_chart _).1, ite_eq_left hi]; omega
    let X : Fin 5 → ℝ := ![u,v,r 0,r 1,r 2]
    have hm := mem_root (j-1) X hu hv (hr1 0) (hr1 1) (by simpa [X,hi] using hr1 2)
    have hh := covered (j-1) (by omega) X hm
    have hre : ![r 0,r 1,r 2] = r := by ext i; fin_cases i <;> rfl
    simp only [hjc,rOf,hkb,Bool.false_eq_true,ite_false,X,Matrix.cons_val,hre] at hh
    refine hh ⟨hu,hv,hr1 0,hr1 1,?_,?_⟩
    · rw [ite_eq_right (by tauto : ¬ (j = 0 ∨ j = 4))]
      exact hr1 2
    · simpa only [rOf,hkb,Bool.false_eq_true,ite_false,X,Matrix.cons_val,hre] using hadm

end Cayley.Projective

end
