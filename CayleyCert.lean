import Cayley.Checker.Tree

/-!
Optional native check of a certificate from the standalone Rust search.
The kernel proof searches in Lean and does not read these files.

    cayleyCert check FILE     -- run the checker natively on the 15 trees

FILE holds the 15 trees in preorder tokens `S<d>`, `D<code>`, `G<s>:<w0>:<w1>`,
`B<a>:<c>:<k>:<w0>:<w1>`.
-/

open Cayley

/-! ## Parsing -/

/-- Read an integer (optionally negative) starting at byte `i`; returns value and end. -/
def readInt (s : ByteArray) (i : Nat) : Int × Nat := Id.run do
  let mut j := i
  let mut neg := false
  if h : j < s.size then
    if s[j] = 45 then
      neg := true
      j := j + 1
  let mut v : Nat := 0
  for _ in [0:40] do
    if h : j < s.size then
      let c := s[j]
      if 48 ≤ c && c ≤ 57 then
        v := v * 10 + (c.toNat - 48)
        j := j + 1
  return (if neg then -(v : Int) else v, j)

/-- Parse one tree in preorder from position `i` (skipping one separator after each token). -/
def parseTree (s : ByteArray) : Nat → Nat → Option (Checker.Tree × Nat)
  | 0, _ => none
  | fuel + 1, i =>
    if h : i < s.size then
      let c := s[i]
      if c = 83 then -- 'S'
        let (d, j) := readInt s (i + 1)
        if 0 ≤ d ∧ d < 5 then
          match parseTree s fuel (j + 1) with
          | none => none
          | some (l, k) =>
            match parseTree s fuel k with
            | none => none
            | some (r, m) => some (.split d.toNat l r, m)
        else none
      else if c = 68 then -- 'D'
        let (code, j) := readInt s (i + 1)
        some (.dom code.toNat, j + 1)
      else if c = 71 then -- 'G'
        let (sv, j) := readInt s (i + 1)
        let (w0, k) := readInt s (j + 1)
        let (w1, m) := readInt s (k + 1)
        some (.gap sv.toNat w0 w1, m + 1)
      else if c = 66 then -- 'B'
        let (a, j) := readInt s (i + 1)
        let (c', k) := readInt s (j + 1)
        let (kk, m) := readInt s (k + 1)
        let (w0, n) := readInt s (m + 1)
        let (w1, o) := readInt s (n + 1)
        some (.blend a.toNat c'.toNat kk.toNat w0 w1, o + 1)
      else none
    else none

/-- Parse the 15 trees. -/
def parseAll (s : ByteArray) : Option (Array Checker.Tree) := Id.run do
  let mut i := 0
  let mut out : Array Checker.Tree := #[]
  for _ in [0:15] do
    match parseTree s 200 i with
    | none => return none
    | some (t, j) =>
      out := out.push t
      i := j
  if i < s.size then return none
  return some out

/-- Kernel-walk pairs at depth `d` (for parallel native validation). -/
def kFrontier : Nat → Checker.Box → Checker.Tree → List (Checker.Box × Checker.Tree)
  | d + 1, b, .split dim l r => kFrontier d (b.split dim).1 l ++ kFrontier d (b.split dim).2 r
  | _, b, t => [(b, t)]

def maxK (b : Checker.Box) : Checker.Tree → Nat
  | .split d l r => max (maxK (b.split d).1 l) (maxK (b.split d).2 r)
  | _ => b.K

def main (args : List String) : IO UInt32 := do
  if let ["check", path] := args then
    let data ← IO.FS.readFile path
    match parseAll data.toUTF8 with
    | none => return 1
    | some ts =>
      let t0 ← IO.monoMsNow
      let mut tasks := #[]
      let mut mk := 0
      for kt in ts, r in [:ts.size] do
        mk := max mk (maxK (Checker.rootBox r) kt)
        for (b, t) in kFrontier 10 (Checker.rootBox r) kt do
          tasks := tasks.push (r, Task.spawn fun _ => Checker.checkTree b t)
      let mut bad := 0
      for (r, t) in tasks do
        if !t.get then
          bad := bad + 1
          if bad ≤ 5 then IO.println s!"check: reject in root {r}"
      let t1 ← IO.monoMsNow
      IO.println s!"check: {tasks.size} tasks, {bad} rejected, max K {mk}, {t1 - t0} ms"
      return if bad == 0 then 0 else 1
  IO.println "usage: cayleyCert check FILE"
  return 1
