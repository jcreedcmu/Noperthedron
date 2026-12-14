module

public import Cayley.Checker.Tree

/-!
# Finding Cayley certificates

This is untrusted, native code. Only boxes and integer witnesses cross the
boundary to the proof. We use the checker's own dyadic splits and tables.

The gap polynomial is quadratic in each variable. The outer rotation
depends only on the first two variables, the relative rotation on the
last three. We can therefore search using 9 and 27 matrix controls
separately. See `Cayley/DESIGN.md` for the separating inequalities.
-/

namespace Cayley.Search

open Checker

structure V where
  x : Float
  y : Float
  z : Float
deriving Inhabited

structure M where
  x : V
  y : V
  z : V
deriving Inhabited

@[inline] def dot (a b : V) : Float := a.x*b.x + a.y*b.y + a.z*b.z
@[inline] def V.scale (a : V) (s : Float) : V := ⟨a.x*s, a.y*s, a.z*s⟩
@[inline] def V.add (a b : V) : V := ⟨a.x+b.x, a.y+b.y, a.z+b.z⟩
@[inline] def M.apply (m : M) (v : V) : V := ⟨dot m.x v, dot m.y v, dot m.z v⟩
def M.transpose (m : M) : M :=
  ⟨⟨m.x.x, m.y.x, m.z.x⟩, ⟨m.x.y, m.y.y, m.z.y⟩, ⟨m.x.z, m.y.z, m.z.z⟩⟩
def M.mul (a b : M) : M :=
  let t := b.transpose
  ⟨t.apply a.x, t.apply a.y, t.apply a.z⟩
def M.scale (m : M) (s : Float) : M := ⟨m.x.scale s, m.y.scale s, m.z.scale s⟩
@[inline] def inner (a b : M) : Float := dot a.x b.x + dot a.y b.y + dot a.z b.z

def verts : Array V := vtxI.toArray.map fun (x, y, z) =>
  ⟨x.toFloat.scaleB (-160), y.toFloat.scaleB (-160), z.toFloat.scaleB (-160)⟩

def matrix (m : I9) (den : Int) : M :=
  let (a, b, c, d, e, f, g, h, i) := m
  let r (x y z : Int) : V := ⟨x.toFloat, y.toFloat, z.toFloat⟩
  (M.mk (r a b c) (r d e f) (r g h i)).scale (1 / den.toFloat)

def charts := (Array.range 5).map fun j => matrix (chartMI j) (chartKI j)
-- Follow the checker's ordering of the two score bases for each symmetry.
def orbit := (Array.range 30).map fun i =>
  let a := if i % 2 == 0 then 0 else 4
  matrix (orbC (i / 2) a) (chartKI a * p2 80)

/-- Values of x and x² at a quadratic Bernstein control. For an interval
[l, h], the three controls of x² are l², lh, h². At the centre we also
need ordinary evaluation, denoted by index 3. -/
structure Axis where
  c : Float
  h : Float
deriving Inhabited

structure Coord where
  v : Float
  sq : Float

def Axis.atIndex (a : Axis) (i : Nat) : Coord :=
  if i == 1 then ⟨a.c, a.c*a.c - a.h*a.h⟩ else
  let x := if i == 0 then a.c - a.h else if i == 2 then a.c + a.h else a.c
  ⟨x, x*x⟩

def axes (b : Box) : Array Axis :=
  let u := 1 / (p2 b.K).toFloat
  (Array.range 5).map fun i => ⟨(b.c.getD i 0).toFloat*u, (b.h.getD i 0).toFloat*u⟩

def outer (a : Array Axis) (i j : Nat) : M :=
  let u := a[0]!.atIndex i
  let v := a[1]!.atIndex j
  let uv := -2*u.v*v.v
  ⟨⟨1+v.sq-u.sq, uv, -2*u.v⟩, ⟨uv, 1+u.sq-v.sq, -2*v.v⟩,
    ⟨2*u.v, 2*v.v, 1-u.sq-v.sq⟩⟩

/-- A control of the relative rotation numerator and denominator. In a
blown-up chart, use the same ρ² control in every quadratic term. -/
def relative (b : Box) (a : Array Axis) (i j k : Nat) : M × Float :=
  let p := a[2]!.atIndex i
  let q := a[3]!.atIndex j
  let r := a[4]!.atIndex k
  let (x, y, z, t) := if b.chart == 0 || b.chart == 4 then
    let s : Coord := ⟨if b.face % 2 == 0 then 1 else -1, 1⟩
    let (x, y, z) := gFace b.face s p q
    (x, y, z, r)
  else (p, q, r, Coord.mk 1 1)
  let xx := x.sq*t.sq
  let yy := y.sq*t.sq
  let zz := z.sq*t.sq
  let xy := x.v*y.v*t.sq
  let yz := y.v*z.v*t.sq
  let xz := x.v*z.v*t.sq
  let n : M :=
    ⟨⟨1+xx-yy-zz, 2*(xy-z.v*t.v), 2*(xz+y.v*t.v)⟩,
     ⟨2*(xy+z.v*t.v), 1+yy-xx-zz, 2*(yz-x.v*t.v)⟩,
     ⟨2*(xz-y.v*t.v), 2*(yz+x.v*t.v), 1+zz-xx-yy⟩⟩
  (charts[b.chart]!.mul n, 1+xx+yy+zz)

def halfTurn (o : M) : M :=
  let n := o.z
  let d := 2 / dot n n
  ⟨⟨d*n.x*n.x-1, d*n.x*n.y, d*n.x*n.z⟩,
   ⟨d*n.y*n.x, d*n.y*n.y-1, d*n.y*n.z⟩,
   ⟨d*n.z*n.x, d*n.z*n.y, d*n.z*n.z-1⟩⟩

def target (q : M) (d : Float) := max (inner charts[0]! q) (inner charts[4]! q - d/8)

/-- A domain inequality must hold at the centre and at all corners.
Only run the exact polynomial test on candidates surviving this filter. -/
def domain (b : Box) (a : Array Axis) (o q : M) (d : Float) : Option Tree := Id.run do
  let base := inner charts[b.chart]! q
  for i in [0:5] do
    if inner charts[i]! q > base + 1e-9 && pChartOK b i then return some (.dom (2+i))
  let score := target q d
  let hq := (halfTurn o).mul q
  let mut corners := #[]
  let mut turns := #[]
  for i in [2:60] do
    let m := orbit[i%30]!
    let bias : Float := if i%2 == 0 then 0 else 0.125
    if inner m (if i < 30 then q else hq) <= score + bias*d + 1e-9 then continue
    if corners.isEmpty then
      for j in [0:8] do
        let (n, e) := relative b a (2*(j%2)) (2*(j/2%2)) (2*(j/4))
        corners := corners.push (n, e, target n e)
    let mut ok := true
    if i < 30 then
      for (n, e, s) in corners do
        if inner m n <= s + bias*e + 1e-9 then
          ok := false
          break
    else
      if turns.isEmpty then
        for j in [0:4] do
          turns := turns.push (halfTurn (outer a (2*(j%2)) (2*(j/2))))
      for h in turns do
        let hm := h.mul m
        for (n, e, s) in corners do
          if inner hm n <= s + bias*e + 1e-9 then
            ok := false
            break
        if !ok then break
    if ok && pDomOK b (7+i) then return some (.dom (7+i))
  return none

/-! ## Finding a fixed separating direction -/

structure Net where
  rows : Array M
  points : Array M

def controls (b : Box) (a : Array Axis) : Option Net := Id.run do
  let mut points := Array.emptyWithCapacity 27
  for k in [0:3] do
    for j in [0:3] do
      for i in [0:3] do
        let (n, d) := relative b a i j k
        -- Only divide by positive controls. Split very coarse boxes instead.
        if d < 0.1 then return none
        points := points.push (n.scale (1/d))
  -- Try opposite corners first.
  return some ⟨#[0, 8, 2, 6, 1, 7, 3, 5, 4].map (fun i => outer a (i%3) (i/3)), points⟩

def eps : Float := 1e-10

/-- At an endpoint t, find a violated inequality and its slope. With
w = a + t b, compare min_j w·Q_j S to max_T w·T by two independent scans. -/
def constraint (verts q : Array V) (pair : Nat) (w b : V) : Float × Float := Id.run do
  let mut best := -1e20
  let mut p := verts[0]!
  for i in [:verts.size] do
    let v := verts[i]!
    let h := dot w v
    if h > best && i != pair then
      best := h
      p := v
  let mut start := 0
  if pair < verts.size then
    -- At ρ=0 the first nine controls equal the pair. It must beat
    -- every other T. The remaining controls must beat the pair.
    let v := verts[pair]!
    let h := dot w v
    if h - best <= eps then return (h - best, dot b v - dot b p)
    best := h
    p := v
    start := 9
  let mut worst := 1e20
  let mut r := q[0]!
  for j in [start:q.size] do
    let h := dot w q[j]!
    if h < worst then
      worst := h
      r := q[j]!
  return (worst - best, dot b r - dot b p)

/-- Each constraint is linear in t. A failed endpoint cuts off an interval,
and once both endpoints pass, so does everything in between. -/
def direction (verts : Array V) (net : Net) (s normal : V) (pair : Nat) : Option (Int × Int) := Id.run do
  let flip := normal.y.abs > normal.x.abs
  let sign : Float := if (if flip then normal.y else normal.x) < 0 then -1 else 1
  let q := net.points.map (·.apply s)
  let mut lo : Float := -2
  let mut hi : Float := 2
  for row in net.rows do
    let a := (if flip then row.y else row.x).scale sign
    let b := if flip then row.x else row.y
    for left in [true, false] do
      repeat
        let t := if left then lo else hi
        let (gap, slope) := constraint verts q pair (a.add (b.scale t)) b
        if gap > eps then break
        if (if left then slope <= 0 else slope >= 0) then return none
        let cut := t + (2*eps - gap) / slope
        if !cut.isFinite || cut == t then return none
        if left then lo := cut else hi := cut
        if lo >= hi then return none
  -- Smallest denominator in the open interval, subject to the checker's guard.
  for d in [1:1025] do
    let f := d.toUInt64.toFloat
    let n := (lo*f).floor + 1
    if n.abs <= 1024 && n < hi*f then
      let i := (sign*f).toInt64.toInt
      let j := n.toInt64.toInt
      return some (if flip then (j, i) else (i, j))
  return none

/-- Upper or lower convex chain in the projection. -/
def chain (points : Array V) : Array V := Id.run do
  let mut hull := #[]
  for p in points do
    while hull.size >= 2 do
      let a : V := hull[hull.size-2]!
      let b : V := hull.back!
      if (b.x-a.x)*(p.y-a.y) > (p.x-a.x)*(b.y-a.y) then break
      hull := hull.pop
    hull := hull.push p
  return hull.pop

/-- The outer shadow at the centre, represented by its supporting lines. -/
def edges (o : M) : Array V := Id.run do
  let p := (verts.map (o.apply ·)).qsort fun a b =>
    a.x < b.x || (a.x == b.x && a.y < b.y)
  let h := chain p ++ chain p.reverse
  let mut out := #[]
  for i in [:h.size] do
    let a := h[i]!
    let b := h[(i+1)%h.size]!
    let x := b.y-a.y
    let y := a.x-b.x
    let l := (x*x+y*y).sqrt
    out := out.push (V.mk (x/l) (y/l) ((x*a.x+y*a.y)/l))
  return out

def score (lines : Array V) (p : V) : Float × V := Id.run do
  let mut gap := -1e20
  let mut normal := default
  for w in lines do
    let g := w.x*p.x+w.y*p.y-w.z
    if g > gap then
      gap := g
      normal := w
  return (gap, normal)

/-- Signed maximum edge violation at one pose, the corresponding inner vertex
and the number of outer hull edges. Normalize the outer numerator to report
distances in the original coordinates. This is a floating-point diagnostic. -/
public def probe (root : Nat) (x : Array Float) : Except String (Float × Nat × Nat) := do
  if root >= 15 || x.size != 5 then throw "expected root 0–14 and five coordinates"
  let b := rootBox root
  let bounds := axes b
  for i in [:5] do
    let a := bounds[i]!
    if !x[i]!.isFinite || x[i]! < a.c - a.h || x[i]! > a.c + a.h then
      throw s!"coordinate {i} outside [{a.c - a.h}, {a.c + a.h}]"
  let a := x.map fun v => Axis.mk v 0
  let u := x[0]!
  let v := x[1]!
  let o := (outer a 3 3).scale (1 / (1 + u*u + v*v))
  let (q, d) := relative b a 3 3 3
  let lines := edges o
  let rot := o.mul (q.scale (1/d))
  let mut best := (-1e20, 0)
  for i in [:verts.size] do
    let (g, _) := score lines (rot.apply verts[i]!)
    if g > best.1 then best := (g, i)
  return (best.1, best.2, lines.size)

/-- Try vertices outside the shadow at the centre, then short blends
starting from the six most promising vertices. Antipodes are equivalent. -/
def witness (b : Box) (a : Array Axis) (o q : M) (d : Float) : Option Tree := do
  let net ← controls b a
  let lines := edges o
  let rot := o.mul (q.scale (1/d))
  let proj := verts.map (rot.apply ·)
  let mut pool := #[]
  for i in [:proj.size] do
    let v := proj[i]!
    if v.x < 0 then continue
    let (g, w) := score lines v
    if g > 0 then pool := pool.push (g, i, w)
  pool := pool.qsort fun x y => x.1 > y.1
  let contact := a[4]!.c == a[4]!.h
  for (_, i, w) in pool do
    let pair := if contact then (pairOf b.chart i).getD verts.size else verts.size
    if let some (x, y) := direction verts net verts[i]! w pair then return .gap i x y
  -- At the identity a blend cannot strictly beat both endpoints.
  guard (!(contact && b.chart == 0))
  for l in [:min 6 pool.size] do
    let i := pool[l]!.2.1
    for j in [:proj.size] do
      if i == j then continue
      let dx := proj[i]!.x - proj[j]!.x
      let dy := proj[i]!.y - proj[j]!.y
      if dx*dx + dy*dy > 0.4 then continue
      for k in [1:5] do
        let t := k.toUInt64.toFloat / 8
        let (g, w) := score lines ⟨proj[i]!.x-dx*t, proj[i]!.y-dy*t, 0⟩
        if g <= 0 then break
        let s := (verts[i]!.scale (1-t)).add (verts[j]!.scale t)
        if let some (x, y) := direction verts net s w verts.size then return .blend i j k x y
  none

def leaf (b : Box) : Option Tree := Id.run do
  if pDomOK b 0 then return some (.dom 0)
  if pDomOK b 1 then return some (.dom 1)
  let a := axes b
  let o := outer a 3 3
  let (q, d) := relative b a 3 3 3
  if let some t := domain b a o q d then return some t
  return witness b a o q d

/-- Prefer wide coordinates, with additional weight on ρ. The divided gap
depends on the face coordinates even for small ρ. -/
def order (b : Box) : Array Nat :=
  let a := axes b
  let width (i : Nat) :=
    let h := a[i]!.h
    let w := if i < 2 then h else if b.chart == 0 || b.chart == 4 then
        if i == 4 then h else h * max 0.25 (a[4]!.c + a[4]!.h)
      else h / (1 + a[i]!.c*a[i]!.c).sqrt
    if i == 4 then 1.5*w else w
  (Array.range 5).qsort fun i j => width i > width j || (width i == width j && i < j)

structure Split where
  axis : Nat
  l : Option Tree
  r : Option Tree

/-- One step of look-ahead. Keep the witnesses so children never redo work. -/
def choose (b : Box) : Split := Id.run do
  let ds := order b
  let mut best : Split := ⟨ds[0]!, none, none⟩
  for d in ds do
    let (x, y) := b.split d
    let l := leaf x
    let r := leaf y
    if l.isSome && r.isSome then return ⟨d, l, r⟩
    if (l.isSome || r.isSome) && best.l.isNone && best.r.isNone then best := ⟨d, l, r⟩
  return best

/-- Bound both recursion depth and total retained leaves, even if the
heuristic fails to find useful witnesses. Return the remaining leaf budget. -/
def solve (b : Box) (depth budget : Nat) (known : Option Tree) : Except String (Tree × Nat) := do
  if budget == 0 then throw "search leaf budget exhausted"
  if let some t := known then return (t, budget - 1)
  match depth with
  | 0 => throw s!"search depth exhausted on chart {b.chart}, face {b.face}, c={b.c}, h={b.h}"
  | n+1 =>
    let s := choose b
    let (x, y) := b.split s.axis
    let (l, k) ← solve x n budget s.l
    let (r, k) ← solve y n k s.r
    return (.split s.axis l r, k)

/-- Four preliminary bisections give 16 independent jobs per root.
The kernel proof and text exporter both use this order, lower half first. -/
public def pieceAxes (r : Nat) : List Nat :=
  if r < 3 then [2, 3, 4, 0] else if r < 9 then [2, 3, 0, 2] else [2, 3, 2, 3]

public def pieceBox (r i : Nat) : Box := Id.run do
  let mut b := rootBox r
  for d in pieceAxes r, bit in [8, 4, 2, 1] do
    let (x, y) := b.split d
    b := if i &&& bit == 0 then x else y
  return b

/-- Search one sixteenth of one root box. -/
public def search (b : Box) : Except String Tree :=
  (solve b 50 8192 (leaf b)).map Prod.fst

end Cayley.Search
