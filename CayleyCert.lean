module

import CayleySearch
import Lean.Data.Json.Parser

/-!
Standalone search, projective certificate export, and native validation.
The kernel proof runs the same search without reading or writing these files.
-/

open Cayley Cayley.Checker

namespace CayleyCert

/-! ## Text format

The P2 header precedes 12 trees in rootBox order. Each split is followed by the lower subtree and
then the upper subtree. Only the split axes and leaf witnesses are stored. -/

def encodeNormal (a : Normal) := s!"{a.top}:{a.x}:{a.y}:{a.z}"

def encode (out : String) : Tree → String
  | .split d l r => encode (encode (out ++ s!"S{d} ") l) r
  | .dom c => out ++ s!"D{c} "
  | .witness i j k a d => out ++ s!"W{i}:{j}:{k}:{encodeNormal a}:{encodeNormal d} "

section
open Std.Internal.Parsec Std.Internal.Parsec.String

private def signed : Parser Int := do
  if (← peek?) == some '-' then
    skip
    return -(← digits : Nat)
  return (← digits)

private def parseNormal : Parser Normal := do
  return ⟨← skipChar ':' *> digits, ← skipChar ':' *> signed,
    ← skipChar ':' *> signed, ← skipChar ':' *> signed⟩

private def separator : Parser Unit := do
  if let some c ← peek? then
    unless c.isWhitespace do fail "expected whitespace between tree tokens"
    ws

def parseTree : Nat → Parser Tree
  | 0 => fail "tree too deep"
  | n+1 => do
    let t ← match ← any with
      | 'S' => do
        let d ← digits
        if d >= 5 then fail "invalid split axis"
        separator
        return Tree.split d (← parseTree n) (← parseTree n)
      | 'D' => do
        let code ← digits
        if code >= 120 then fail "invalid orbit code"
        pure (Tree.dom code)
      | 'W' => pure (Tree.witness (← digits) (← skipChar ':' *> digits) (← skipChar ':' *> digits)
          (← parseNormal) (← parseNormal))
      | c => fail s!"unknown tree token '{c}'"
    separator
    return t

def parseAll (s : String) : Except String (Array Tree) := Parser.run (do
  ws
  skipString "P2"
  separator
  let mut roots := #[]
  for _ in [:12] do
    roots := roots.push (← parseTree 200)
  eof
  return roots) s

end

/-! ## Statistics and search -/

structure Stats where
  gap : Nat := 0
  blend : Nat := 0
  dom : Nat := 0
  depth : Nat := 0
  maxK : Nat := 0
deriving Inhabited

instance : Add Stats where
  add a b := ⟨a.gap + b.gap, a.blend + b.blend, a.dom + b.dom,
    max a.depth b.depth, max a.maxK b.maxK⟩

instance : ToString Stats where
  toString s := s!"{s.gap + s.blend + s.dom} leaves ({s.gap} gap, {s.blend} blend, {s.dom} domain), " ++
    s!"depth {s.depth}, max K {s.maxK}"

def stats (b : Box) (depth : Nat) : Tree → Stats
  | .split d l r =>
    let (x, y) := b.split d
    stats x (depth+1) l + stats y (depth+1) r
  | .witness _ _ 0 _ _ => { gap := 1, depth, maxK := b.K }
  | .witness .. => { blend := 1, depth, maxK := b.K }
  | .dom .. => { dom := 1, depth, maxK := b.K }

/-- Keep only the statistics and optional text after each bounded search. -/
def searchPiece (r i : Nat) (write : Bool) : Except String (Stats × String) := do
  let b := Search.pieceBox r i
  let t ← Search.search b
  return (stats b (Search.pieceAxes r).length t, if write then encode "" t else "")

/-- Restore the initial splits in geometric order, independently of task order. -/
def assemble (r i : Nat) (jobs : Array (Task (Except String (Stats × String))))
    (write : Bool) : List Nat → IO (Stats × String)
  | [] => do
    match jobs[i]!.get with
    | .ok p => return p
    | .error e => throw <| IO.userError s!"root {r}, piece {i}: {e}"
  | d :: ds => do
    let (sl, l) ← assemble r (2*i) jobs write ds
    let (sr, h) ← assemble r (2*i+1) jobs write ds
    return (sl + sr, if write then s!"S{d} " ++ l ++ h else "")

def search (roots : List Nat) (path : Option System.FilePath) : IO Unit := do
  let t0 ← IO.monoMsNow
  let work := roots.map fun r =>
    (Array.range 16).map fun i => Task.spawn fun _ => searchPiece r i path.isSome
  let mut total : Stats := {}
  let mut out := "P2 "
  for r in roots, jobs in work do
    let (s, text) ← assemble r 0 jobs path.isSome (Search.pieceAxes r)
    IO.println s!"root {r}: {s}"
    total := total + s
    out := out ++ text
  if let some file := path then
    if let some dir := file.parent then IO.FS.createDirAll dir
    IO.FS.writeFile file out
    IO.println s!"wrote {out.utf8ByteSize} bytes to {file}"
  IO.println s!"total: {total}, {(← IO.monoMsNow) - t0} ms"

/-! ## Native checking -/

def frontier : Nat → Box → Tree → List (Box × Tree)
  | d+1, b, .split dim l r =>
    let (x, y) := b.split dim
    frontier d x l ++ frontier d y r
  | _, b, t => [(b, t)]

def check (path : System.FilePath) : IO Unit := do
  let t0 ← IO.monoMsNow
  let ts ← IO.ofExcept <| parseAll (← IO.FS.readFile path)
  let mut tasks := #[]
  let mut total : Stats := {}
  for t in ts, r in [:ts.size] do
    let b := rootBox r
    total := total + stats b 0 t
    for (x, p) in frontier 10 b t do
      tasks := tasks.push (r, x, Task.spawn fun _ => checkTree x p)
  for (r, b, job) in tasks do
    unless job.get do
      throw <| IO.userError s!"rejected in root {r} at K={b.K}, c={b.c}, h={b.h}"
  IO.println s!"accepted: {total}, {(← IO.monoMsNow) - t0} ms"

def rootIndex (s : String) : IO Nat := do
  if let some r := s.toNat? then
    if r < 12 then return r
  throw <| IO.userError "expected root index 0–11"

def coordinate (s : String) : IO Float := do
  let .ok (.num n) := Lean.Json.parse s | throw <| IO.userError s!"invalid coordinate: {s}"
  return n.toFloat

/-- Keep small margins visible near aligned configurations. -/
def margin (x : Float) : String :=
  if x == 0 then "0" else
  let e := x.abs.log10.floor
  s!"{x / Float.pow 10 e}e{e.toInt64.toInt}"

def run (args : List String) : IO Unit := do
  match args with
  | ["export", file] => search (List.range 12) (some file)
  | ["search"] => search (List.range 12) none
  | ["search", r] => search [← rootIndex r] none
  | ["check", file] => check file
  | ["probe", r, u, v, x, y, z] =>
    let coords ← #[u, v, x, y, z].mapM coordinate
    let (gap, i, n) ← IO.ofExcept <| Search.probe (← rootIndex r) coords
    IO.println s!"maximum relative edge violation {margin gap} at vertex {i}, outer hull has {n} edges"
  | _ => throw <| IO.userError <|
      "usage: cayleyCert (export FILE | search [ROOT] | check FILE | probe ROOT U V S0 S1 RHO)"

end CayleyCert

public def main (args : List String) : IO UInt32 := do
  try
    CayleyCert.run args
    return 0
  catch e =>
    IO.eprintln s!"cayleyCert: {e}"
    return 1
