module

import all Cayley.Checker.Tree
import all Cayley.Checker.Orbit
import all Cayley.Checker.Quat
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
#guard match probe 0 #[0.25, 0.1, -0.1, 0.3, 0] with
  | .ok (gap, _, _) => gap.abs < 1e-12
  | .error _ => false
#guard (probe 0 #[0.25, 0.1, -0.1, 0.3, -0.1]).toOption.isNone

-- Face 0 has a fixed x coordinate. Its second free coordinate is halved.
#guard (probe 0 #[0.25, 0.1, 0, 0.5, 1.0625]).toOption.isSome
#guard (probe 6 #[0.25, 0.1, 0, 0.5, 1.0625]).toOption.isNone
#guard (probe 12 #[0, 0, 0, 0, 0]).toOption.isNone

-- The mixed pair (0,e₁) maps e₂ to e₂ + e₃. Both diagonals and
-- just one order of the mixed pair should be present.
private def origin : V := ⟨0,0,0⟩
private def ex : V := ⟨1,0,0⟩
#guard match pairMaps 0 #[origin,ex] with
  | some ms =>
    let v := ms[1]!.apply ⟨0,1,0⟩
    ms.size == 3 && v.x == 0 && v.y == 1 && v.z == 1
  | none => false
-- The diagonal denominators are positive, but 1 + e₁ · (-e₁) = 0.
#guard (pairMaps 0 #[ex,ex.scale (-1)]).isNone

-- A witness in each chart, with and without the viewing half-turn.
-- Reversing the common sign must make the same corner checks fail.
private def signedTest (b : Cayley.Checker.Box) (code : Nat) :=
  Cayley.Checker.domain b code && !Cayley.Checker.domain b ((code + 60) % 120)
#guard signedTest ⟨0,0,9,[64,256,-320,-448,187],[64,256,64,64,17]⟩ 76
#guard signedTest ⟨0,0,9,[240,384,-480,-64,255],[16,128,32,64,17]⟩ 99
#guard signedTest ⟨1,0,5,[2,16,-20,-28,11],[2,16,4,4,1]⟩ 77
#guard signedTest ⟨1,0,5,[15,24,-28,-8,13],[1,8,4,8,1]⟩ 54

section
open Cayley.Checker

-- Several vertices share the maximum height. Exempting just one of
-- them cannot give the strict margin required for a contact.
#guard supports ⟨0,0,0,1⟩ false && supports ⟨3,0,0,-1⟩ false
#guard !supports ⟨0,0,0,1⟩ true && !supports ⟨1,0,0,1⟩ false
#guard !supports ⟨0,0,0,2^46⟩ false  -- too large for a signed slot

-- Compare the closed-form minimum with all eight lifted corners on
-- every face, including an interval that reaches zero radius.
#guard (List.range 6).all fun f => [2, 5].all fun r =>
  let b : Box := ⟨0,f,3,[0,0,-4,3,r],[0,0,2,1,2]⟩
  let t : Cayley.Q4 Int := ⟨3,-2,5,-7⟩
  let scores := (List.range 8).map fun i =>
    let p := liftFace f 8 (if i%2 == 0 then -6 else -2) (if i/2%2 == 0 then 2 else 4)
      8 (if i < 4 then r-2 else r+2)
    t.dot ⟨p.w,p.x,p.y,p.z⟩
  scores.min? == some (poseMin b t)

-- At r = (x,0,1/2) the xx numerator is 3/4 + x². Both endpoints
-- pass separately, but the mixed pair contributes 3/4 - 1.
private def lineBox (c h : Int) : Box := ⟨0,4,0,[0,0,c,0,1],[0,0,h,0,0]⟩
private def alongX : Normal := ⟨0,1,0,0⟩
#guard polar (polarData (lineBox (-1) 0) (2^88,0,0) false) alongX
#guard polar (polarData (lineBox 1 0) (2^88,0,0) false) alongX
#guard !polar (polarData (lineBox 0 1) (2^88,0,0) false) alongX

-- Opposite pairs (1,2) and (0,3) share a weight. The first is
-- negative, but their sum and every other coefficient are positive.
private def rect : Box := ⟨0,4,2,[0,0,-2,1,4],[0,0,1,3,0]⟩
private def rectPoint : Int × Int × Int := (-3*2^80,-5*2^80,-3*2^80)
#guard gapScore Int.sub id alongX (polarImage Int.sub id 0 rectPoint false
  (liftFace 4 4 (-1) (-2) 4 4) (liftFace 4 4 (-3) 4 4 4)) < 0
#guard polar (polarData rect rectPoint false) alongX

-- A contact at zero radius has exactly zero displacement and margin.
#guard polar (polarData {lineBox 0 1 with c := [0,0,0,0,0]} (2^88,0,0) true) alongX
-- Check the limits of the uniform bound even for positive values.
#guard !polar (polarData (lineBox 1 0) (2^288,0,0) false) alongX
#guard polar (polarData {rect with K := 16} (2^88,0,0) false) alongX
#guard !polar (polarData {rect with K := 17} (2^88,0,0) false) alongX
#guard !polar (polarData rect rectPoint false) ⟨0,2^46+1,0,0⟩
end

-- Every token kind, both signs, mixed whitespace and the exact root count.
private def sample := "S2 S3 W4:0:0:4:-5:4:1:7:0:1:-2 D7 W1:2:3:5:-1:-1:0:8:6:7:8 "
private def rest := String.join (List.replicate 11 "D1 ")
#guard (parseAll ("  P2 " ++ sample ++ "\n" ++ rest)).toOption.map
  (fun ts => ts.foldl encode "") == some (sample ++ rest)
#guard (parseAll ("P1 " ++ sample ++ rest)).toOption.isNone
#guard (parseAll ("P2 D120 " ++ rest)).toOption.isNone
#guard (parseAll (sample ++ rest)).toOption.isNone
#guard (parseAll ("P2 " ++ rest)).toOption.isNone
#guard (parseAll ("P2 " ++ sample ++ rest ++ "D1")).toOption.isNone
#guard (parseAll ("P2 S5 D0 D0 " ++ rest)).toOption.isNone
#guard (parseAll ("P2 W1:0:0:4:-5:4:1 " ++ rest)).toOption.isNone
#guard (parseAll ("P2 D2x " ++ rest)).toOption.isNone
#guard (parseAll ("P2 G4:-5:4 " ++ rest)).toOption.isNone

-- Simulate parallel jobs with the piece index as a leaf label. Check the
-- complete preorder, including the four levels above the searched pieces.
#eval show IO Unit from do
  let jobs := (Array.range 16).map fun i => Task.pure (.ok (({ dom := 1 } : Stats), s!"D{i} "))
  let (s, text) ← assemble 0 0 jobs true (pieceAxes 0)
  let expected := "S2 S3 S4 S0 D0 D1 S0 D2 D3 S4 S0 D4 D5 S0 D6 D7 " ++
    "S3 S4 S0 D8 D9 S0 D10 D11 S4 S0 D12 D13 S0 D14 D15 "
  unless text == expected && s.dom == 16 do
    throw <| IO.userError "incorrect piece assembly"
