module

public import Cayley.Checker.Leaf

@[expose] public section

/-!
# Kernel tree walk

Boxes are `Box`es (integers over `2^K`); a split halves one radius, doubling the common
scale first when that radius is odd.
-/

namespace Cayley.Checker

inductive Tree where
  | split (d : Nat) (l r : Tree)
  | dom (code : Nat)
  /-- The point ((8-k) vᵢ + k vⱼ) / 8 and two normals with opposite view signs. -/
  | witness (i j k : Nat) (a d : Normal)

/-- Halve the radius in direction `d`. -/
def Box.split (b : Box) (d : Nat) : Box × Box :=
  let hd := b.h.getD d 0
  let cd := b.c.getD d 0
  if hd.toNat % 2 = 0 then
    let h' := hd / 2
    ({ b with c := b.c.set d (cd - h'), h := b.h.set d h' },
     { b with c := b.c.set d (cd + h'), h := b.h.set d h' })
  else
    let c2 := b.c.map (2 * ·)
    let h2 := b.h.map (2 * ·)
    ({ b with K := b.K + 1, c := c2.set d (2 * cd - hd), h := h2.set d hd },
     { b with K := b.K + 1, c := c2.set d (2 * cd + hd), h := h2.set d hd })

/-- The 15 root boxes (scale `2^2`): `u ∈ [0,1]`, `v ∈ [0,1]`, `r ∈ [-1,1]³` (charts 1–3),
`(c, ρ) ∈ [-1,1]² × [0,1]` (chart 0, faces 0–5), `(c, ρ) ∈ [-1,1]² × [0,2]` (chart 4). -/
def rootBox (i : Nat) : Box :=
  if i < 3 then ⟨i + 1, 0, 2, [2, 2, 0, 0, 0], [2, 2, 4, 4, 4]⟩
  else if i < 9 then ⟨0, i - 3, 2, [2, 2, 0, 0, 2], [2, 2, 4, 4, 2]⟩
  else ⟨4, i - 9, 2, [2, 2, 0, 0, 4], [2, 2, 4, 4, 4]⟩

/-- Check every leaf by exact integer arithmetic. -/
def checkTree (b : Box) : Tree → Bool
  | .split d l r => checkTree (b.split d).1 l && checkTree (b.split d).2 r
  | .dom code => domain b code
  | .witness i j k a d => gap b i j k a d

/-- Hide the tree once it has been checked. This lets the kernel check small
subtrees independently, without reducing them again at each ancestor. -/
def Certified (b : Box) : Prop := ∃ t, checkTree b t = true

theorem certified_chunk (b : Box) (t : Tree) (h : checkTree b t = true) : Certified b :=
  ⟨t, h⟩

theorem certified_split (b : Box) (d : Nat)
    (hl : Certified (b.split d).1) (hr : Certified (b.split d).2) : Certified b := by
  obtain ⟨l, hl⟩ := hl
  obtain ⟨r, hr⟩ := hr
  exact ⟨.split d l r, by simp [checkTree, hl, hr]⟩

end Cayley.Checker

end
