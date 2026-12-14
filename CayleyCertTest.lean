module

import all Cayley.Checker.Tree
import all Cayley.Checker.Leaf
import all Cayley.Checker.Data
import all Cayley.Checker.Geometry
import all CayleySearch
import all CayleyCert

/-! Regression tests for the search and the text format. Run after building
`cayleyCert` with `lake env lean CayleyCertTest.lean`. -/

open Cayley.Search CayleyCert

private def X : V := ⟨1, 0, 0⟩
private def I : M := ⟨X, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩⟩
private def net : Net := ⟨Array.replicate 9 I, Array.replicate 27 I⟩

-- The two inequalities require 0.331 < t < 0.334. The simplest choice is 1/3.
#guard direction #[⟨1.331, -1, 0⟩, ⟨0.666, 1, 0⟩] net X X 2 == some (3, 1)
#guard (direction #[⟨1.331, -1, 0⟩, ⟨0.67, 1, 0⟩] net X X 2).isNone

-- Only the first nine controls (ρ = 0) may tie with a paired vertex.
private def contact : Net :=
  { net with points := Array.replicate 9 I ++ Array.replicate 18 { I with x := ⟨1.01, 0, 0⟩ } }
private def points := #[X, V.mk 0 0 0]
#guard (direction points contact X X 2).isNone
#guard (direction points contact X X 0).isSome
#guard (direction points { contact with points := contact.points.set! 10 I } X X 0).isNone

-- On chart 0, ρ = 0 gives identical projections for every outer view.
#guard match probe 3 #[0.25, 0.1, -0.1, 0.3, 0] with
  | .ok (gap, _, _) => gap.abs < 1e-12
  | .error _ => false
#guard (probe 3 #[0.25, 0.1, -0.1, 0.3, -0.1]).toOption.isNone

-- Every token kind, both signs, mixed whitespace and the exact root count.
private def sample := "S2 S3 G4:-5:4 D7 B1:2:3:-1:-1 "
private def rest := String.join (List.replicate 14 "D1 ")
#guard (parseAll ("  " ++ sample ++ "\n" ++ rest)).toOption.map
  (fun ts => ts.foldl encode "") == some (sample ++ rest)
#guard (parseAll rest).toOption.isNone
#guard (parseAll (sample ++ rest ++ "D1")).toOption.isNone
#guard (parseAll ("S5 D0 D0 " ++ rest)).toOption.isNone
#guard (parseAll ("G1:2: " ++ rest)).toOption.isNone
#guard (parseAll ("B1:2:3:-4,5 " ++ rest)).toOption.isNone
#guard (parseAll ("D2x " ++ rest)).toOption.isNone

-- Simulate parallel jobs with the piece index as a leaf label. Check the
-- complete preorder, including the four levels above the searched pieces.
#eval show IO Unit from do
  let jobs := (Array.range 16).map fun i => Task.pure (.ok (({ dom := 1 } : Stats), s!"D{i} "))
  let (s, text) ← assemble 0 0 jobs true (pieceAxes 0)
  let expected := "S2 S3 S4 S0 D0 D1 S0 D2 D3 S4 S0 D4 D5 S0 D6 D7 " ++
    "S3 S4 S0 D8 D9 S0 D10 D11 S4 S0 D12 D13 S0 D14 D15 "
  unless text == expected && s.dom == 16 do
    throw <| IO.userError "incorrect piece assembly"
