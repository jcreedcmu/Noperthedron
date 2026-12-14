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

-- The same point must admit supporting normals on both sides of the view.
private def front := #[view 0 0, view 0.1 1]
private def outside := #[V.mk 2 0 0]
#guard (normal front outside 90 1).isSome
#guard (normal front outside 90 (-1)).isSome
#guard (normal #[view 1 0] outside 90 (-1)).isNone

-- On chart 0, ρ = 0 gives identical projections for every outer view.
#guard match probe 3 #[0.25, 0.1, -0.1, 0.3, 0] with
  | .ok (gap, _, _) => gap.abs < 1e-12
  | .error _ => false
#guard (probe 3 #[0.25, 0.1, -0.1, 0.3, -0.1]).toOption.isNone

-- Every token kind, both signs, mixed whitespace and the exact root count.
private def sample := "S2 S3 W4:0:0:4:-5:4:1:7:0:1:-2 D7 W1:2:3:5:-1:-1:0:8:6:7:8 "
private def rest := String.join (List.replicate 14 "D1 ")
#guard (parseAll ("  P1 " ++ sample ++ "\n" ++ rest)).toOption.map
  (fun ts => ts.foldl encode "") == some (sample ++ rest)
#guard (parseAll (sample ++ rest)).toOption.isNone
#guard (parseAll ("P1 " ++ rest)).toOption.isNone
#guard (parseAll ("P1 " ++ sample ++ rest ++ "D1")).toOption.isNone
#guard (parseAll ("P1 S5 D0 D0 " ++ rest)).toOption.isNone
#guard (parseAll ("P1 W1:0:0:4:-5:4:1 " ++ rest)).toOption.isNone
#guard (parseAll ("P1 D2x " ++ rest)).toOption.isNone
#guard (parseAll ("P1 G4:-5:4 " ++ rest)).toOption.isNone

-- Simulate parallel jobs with the piece index as a leaf label. Check the
-- complete preorder, including the four levels above the searched pieces.
#eval show IO Unit from do
  let jobs := (Array.range 16).map fun i => Task.pure (.ok (({ dom := 1 } : Stats), s!"D{i} "))
  let (s, text) ← assemble 0 0 jobs true (pieceAxes 0)
  let expected := "S4 S2 S3 S0 D0 D1 S0 D2 D3 S3 S0 D4 D5 S0 D6 D7 " ++
    "S2 S3 S0 D8 D9 S0 D10 D11 S3 S0 D12 D13 S0 D14 D15 "
  unless text == expected && s.dom == 16 do
    throw <| IO.userError "incorrect piece assembly"
