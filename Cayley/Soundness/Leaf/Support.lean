module

public import Cayley.Soundness.Bridge
public import Cayley.Soundness.Leaf.View

@[expose] public section

namespace Cayley.Projective
open Cayley.Checker Noperthedron Matrix
open scoped Matrix

noncomputable def innerPt (i j k : ℕ) : ℝ³ :=
  (1 - (k : ℝ)/8) • exactVertex (vIdx i) + ((k : ℝ)/8) • exactVertex (vIdx j)

theorem innerPt_mem {i j k : ℕ} (hk : k ≤ 8) : innerPt i j k ∈ exactHull := by
  have h : (k : ℝ) ≤ 8 := by exact_mod_cast hk
  exact (convex_convexHull ℝ _) (exactVertex_mem_hull _) (exactVertex_mem_hull _)
    (by linarith : 0 ≤ 1 - (k : ℝ)/8) (by positivity : 0 ≤ (k : ℝ)/8) (sub_add_cancel _ _)

noncomputable def vec (a : Normal) : V := ![a.x,a.y,a.z]

/-- The remaining support calculation is the same for both signs. -/
def SupportSound : Prop :=
  ∀ b : Box, Inv b → ∀ i j k : ℕ, i < 90 → j < 90 → k ≤ 8 →
    ∀ (a : Normal) (pos : Bool),
    checkNormal b (polarData b (point i j k) (contact b i k).isSome) (contact b i k) a pos = true →
    ∀ X ∈ b.pts, PointOK b.chart b.face X →
    let y := Qm b.chart (rOf b.face X) *ᵥ (innerPt i j k).ofLp
    0 < vec a ⬝ᵥ y ∧ ∀ T : VertexIndex, vec a ⬝ᵥ (exactVertex T).ofLp ≤ vec a ⬝ᵥ y

theorem gap_of_support (h : SupportSound) : GapSound := by
  intro b hb i j k a d ok X hx hp
  simp only [gap, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨hi,hj⟩,hk⟩,ha⟩,hd⟩ := ok
  have hs := h b hb i j k hi hj hk
  obtain ⟨pa,ga⟩ := hs a true ha X hx hp
  obtain ⟨pd,gd⟩ := hs d false hd X hx hp
  refine ⟨innerPt i j k, innerPt_mem hk, vec a, vec d, ?_, ?_, pa, pd, ga, gd⟩
  · simp only [checkNormal, Bool.and_eq_true, ite_true] at ha
    exact viewOK_sound hx hp.u.1 a.x a.y a.z ha.1.1.1
  · simp only [checkNormal, Bool.and_eq_true, Bool.false_eq_true, ite_false] at hd
    have neg := viewOK_sound hx hp.u.1 (-d.x) (-d.y) (-d.z) hd.1.1.1
    have eq : ![((-d.x : ℤ):ℝ),(-d.y:ℤ),(-d.z:ℤ)] = -vec d := by
      ext l
      fin_cases l <;> simp [vec]
    rw [eq, dotProduct_neg] at neg
    exact neg_pos.mp neg

end Cayley.Projective

end
