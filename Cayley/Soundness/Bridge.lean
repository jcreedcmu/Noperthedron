module

public import Cayley.Soundness.Tree
public import Cayley.Soundness.Reduction.Zone

@[expose] public section

namespace Cayley.Projective
open Cayley.Checker Noperthedron
open scoped Matrix

structure PointOK (j f : ℕ) (X : Fin 5 → ℝ) : Prop where
  u : X 0 ∈ Set.Icc (0 : ℝ) 1
  v : X 1 ∈ Set.Icc (0 : ℝ) 1
  first : |X 2| ≤ 1
  second : |X 3| ≤ 1
  radial : 0 ≤ X 4 ∧ X 4 ≤ 17/16
  admissible : ∃ a, j = idx a ∧ Wins a (rOf f X) (view (X 0) (X 1))

def Excluded (b : Box) : Prop :=
  ∀ X ∈ b.pts, PointOK b.chart b.face X →
    Blocked (view (X 0) (X 1)) (Qm b.chart (rOf b.face X))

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

theorem root_inv (i : ℕ) (hi : i < 12) : Inv (rootBox i) := by
  unfold rootBox
  split_ifs <;> refine ⟨?_, ?_, rfl, rfl, ?_, ?_⟩
  all_goals first | (dsimp only; omega) | (intro k; fin_cases k <;> dsimp only <;> decide)

theorem mem_root (i : ℕ) (X : Fin 5 → ℝ) (hu : X 0 ∈ Set.Icc (0 : ℝ) 1)
    (hv : X 1 ∈ Set.Icc (0 : ℝ) 1) (h2 : |X 2| ≤ 1) (h3 : |X 3| ≤ 1)
    (h4 : 0 ≤ X 4 ∧ X 4 ≤ (if i < 6 then 17/16 else 1)) :
    X ∈ (rootBox i).pts := by
  rw [abs_le] at h2 h3
  obtain ⟨_, _⟩ := hu
  obtain ⟨_, _⟩ := hv
  intro k
  rw [abs_le]
  unfold rootBox
  split_ifs at * <;> fin_cases k <;>
    simp <;> constructor <;> linarith

theorem sufficient (hd : DomainSound) (hg : GapSound) (roots : ∀ i : Fin 12, Certified (rootBox i)) :
    ¬ IsRupert exactVerts := by
  have covered (i : ℕ) (hi : i < 12) : Excluded (rootBox i) := by
    obtain ⟨t,h⟩ := roots ⟨i,hi⟩
    exact tree_sound hd hg t _ (root_inv i hi) h
  apply not_rupert_of_cover
  intro u hu v hv j r hrb hw
  obtain ⟨f,hf,ρ,s0,s1,h0,hR,hs0,hs1,hr⟩ := exists_face (stretch r) _ hrb
  have he : ρ • squash (faceR f s0 s1) = r := by
    have eq := congrArg squash hr
    convert eq using 1
    · funext i; fin_cases i <;> simp [squash]; ring
    · funext i; fin_cases i <;> simp [squash,stretch]
  let i := (if j then 6 else 0) + f
  have hc : (rootBox i).chart = idx j := by cases j <;> simp [rootBox,i,idx,hf]
  have hf' : (rootBox i).face = f := by cases j <;> simp [rootBox,i,hf]
  let X : Fin 5 → ℝ := ![u,v,s0,s1,ρ]
  have hm := mem_root i X hu hv hs0 hs1 (by
    cases j <;> simp [X,i,radius,hf] at * <;> exact ⟨h0,hR⟩)
  have hh := covered i (by unfold i; split <;> omega) X hm
  simp only [hc,hf',rOf,X,Matrix.cons_val,he] at hh
  refine hh ⟨hu,hv,hs0,hs1,⟨h0,hR.trans ?_⟩,j,rfl,?_⟩
  · cases j <;> norm_num [radius]
  · simpa only [rOf,X,Matrix.cons_val,he] using hw

end Cayley.Projective

end
