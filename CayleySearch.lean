module

public import Cayley.Checker.Tree

/-!
# Searching for two supporting normals

This floating-point search is untrusted. It proposes two normals by clipping
a polygon in a two-dimensional slice of the cone of supporting functionals.
All decisions, including rounding the normals, are checked with integer arithmetic.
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
def verts : Array V := vtxI.toArray.map fun (x, y, z) =>
  ⟨x.toFloat.scaleB (-80), y.toFloat.scaleB (-80), z.toFloat.scaleB (-80)⟩

structure Axis where
  c : Float
  h : Float
deriving Inhabited

@[inline] def Axis.endpoint (a : Axis) (bit : Nat) : Float :=
  if bit % 2 == 0 then a.c - a.h else a.c + a.h

def axes (b : Box) : Array Axis :=
  let u := 1 / (p2 b.K).toFloat
  (Array.range 5).map fun i => ⟨(b.c.getD i 0).toFloat*u, (b.h.getD i 0).toFloat*u⟩

def rotation (face : Nat) (s t ρ : Float) : V :=
  let (x,y,z) := gFace face (if face%2 == 0 then 1 else -1) s t
  ⟨x*ρ,y*ρ,z*ρ/2⟩

def corner (face : Nat) (a : Array Axis) (i : Nat) : V :=
  rotation face (a[2]!.endpoint i) (a[3]!.endpoint (i/2)) (a[4]!.endpoint (i/4))

/-- The radius field contributes only to the checker's rounding margin. -/
@[inline] def column (chart : Nat) (u v : V) (s : Int × Int × Int) : Lift Float :=
  polarImage (· - ·) Int.toFloat chart s false ⟨1,u.x,u.y,u.z,0⟩ ⟨1,v.x,v.y,v.z,0⟩

/-- Evaluate the checker's polarized map on the three basis vectors.
On the diagonal this gives the ordinary rotation after division by d. -/
@[inline] def polarMatrix (chart : Nat) (u v : V) : M × Float :=
  let x := column chart u v (1,0,0)
  let y := column chart u v (0,1,0)
  let z := column chart u v (0,0,1)
  (⟨⟨x.x,y.x,z.x⟩, ⟨x.y,y.y,z.y⟩, ⟨x.z,y.z,z.z⟩⟩, x.w)

/-- Evaluate the fixed chart once at the identity. This avoids converting
its large integer coefficients for every pair of corners. -/
def charts := (Array.range 2).map fun j =>
  let (m,d) := polarMatrix j ⟨0,0,0⟩ ⟨0,0,0⟩
  m.scale (1/d)

def relative (chart : Nat) (u v : V) : M × Float :=
  let (m,d) := polarMatrix 0 u v
  (if chart == 0 then m else charts[chart]!.mul m, d)

/-- A positive denominator turns each pair constraint into a support
comparison. If a denominator is nonpositive, leave this box for subdivision.
The four corners at zero radius all represent the same point. -/
def pairMaps (chart : Nat) (corners : Array V) : Option (Array M) := do
  let mut ms := #[]
  for i in [:corners.size] do
    for j in [:i+1] do
      let (m,d) := relative chart corners[i]! corners[j]!
      guard (d > 0)
      ms := ms.push (m.scale (1/d))
  return ms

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

@[inline] def sub (a b : V) : V := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
@[inline] def cross (a b : V) : V :=
  ⟨a.y*b.z-a.z*b.y, a.z*b.x-a.x*b.z, a.x*b.y-a.y*b.x⟩
def unit (a : V) := a.scale (1 / (dot a a).sqrt)
def view (u v : Float) : V := ⟨u, 57/128*u*v, 1-u⟩

abbrev H := Q4 Float

def base (j : Bool) : H :=
  let q := Q4.base j
  ⟨q.w.toFloat/1e10, q.x.toFloat/1e10, q.y.toFloat/1e10, q.z.toFloat/1e10⟩

def tests := (Array.range 30).map fun i =>
  let k := i/2
  (base (i%2 == 1)).prod ⟨(cosM k).toFloat.scaleB (-80),0,0,-(sinM k).toFloat.scaleB (-80)⟩

def exclusion (b : Box) (center : V) (corners views : Array V) (n : V) : Option Tree := Id.run do
  let B := base (b.chart == 1)
  let q (r : V) := B.prod ⟨1,r.x,r.y,r.z⟩
  let half (v : V) : H := ⟨0,v.x,v.y,v.z⟩
  let p := q center
  let h := (half n).prod p
  let qs := corners.map q
  let threshold := B.sq + 1e-9
  for k in [:60] do
    let t := tests[k%30]?.getD ⟨0,0,0,0⟩
    let d := (if k < 30 then p else h).dot t
    if d.abs <= threshold then continue
    let w := if d < 0 then t.times (-1) else t
    let beats (c : H) := qs.all fun r => r.dot c > threshold
    if k < 30 then
      if !beats w then continue
    else
      let mut ok := true
      for i in [:4] do
        if !beats (((half (unit views[i]!)).times (-1)).prod w) then
          ok := false
          break
      if !ok then continue
    return some (.dom (if d < 0 then k + 60 else k))
  return none

/-- Find the most violated inequality. Near a contact, require the matched
vertex to win on the outer hull and the moving point to beat that vertex. -/
def worst (q : Array V) (pair : Nat) (w : V) : V := Id.run do
  let mut a := q[0]!
  let mut b := verts[if pair == 0 then 1 else 0]!
  let mut lo := dot a w
  let mut hi := dot b w
  for p in q do
    let v := dot p w
    if v < lo then
      lo := v
      a := p
  for p in verts, i in [:verts.size] do
    let v := dot p w
    if v > hi && i != pair then
      hi := v
      b := p
  if pair >= 90 then return sub a b
  let p := verts[pair]!
  return if dot p w - hi < lo - dot p w then sub p b else sub a p

def rounded (w : V) : Normal := Id.run do
  let mut top := 0
  for i in [1:90] do
    if dot verts[i]! w > dot verts[top]! w then top := i
  let z (x : Float) := (x.scaleB 42).round.toInt64.toInt
  return ⟨top, z w.x, z w.y, z w.z⟩

/-- Intersect the cone with the plane w·q₀ = 1. At each step cut away
the side of one failed constraint containing the current centroid. -/
def normal (views q : Array V) (pair : Nat) (sign : Float) : Option Normal := Id.run do
  let eps := 1e-9
  let x := q[0]!
  let b := unit (cross x (if x.x.abs < 0.5 then ⟨1,0,0⟩ else ⟨0,1,0⟩))
  let c := unit (cross x b)
  let a := x.scale (1 / dot x x)
  let corner (s t : Float) := (a.add (b.scale s)).add (c.scale t)
  let mut poly := #[corner (-4) (-4), corner 4 (-4), corner 4 4, corner (-4) 4]
  for _ in [:100] do
    if poly.isEmpty then break
    let w := (poly.foldl V.add ⟨0,0,0⟩).scale (1 / poly.size.toUInt64.toFloat)
    let mut d := worst q pair w
    for v in views do
      if sign * dot v w < dot d w then d := v.scale sign
    if dot d w >= eps - 1e-14 then return some (rounded w)
    let mut cut := #[]
    let mut p := poly.back!
    let mut u := dot p d - eps
    for r in poly do
      let v := dot r d - eps
      if (u >= 0) != (v >= 0) then cut := cut.push (p.add ((sub r p).scale (u/(u-v))))
      if v >= 0 then cut := cut.push r
      p := r
      u := v
    poly := cut
  return none

def candidate (b : Box) (views : Array V) (ms : Array M) (i j k : Nat) : Option Tree := do
  let s := ((verts[i]!.scale (8-k.toUInt64.toFloat)).add (verts[j]!.scale k.toUInt64.toFloat)).scale 0.125
  let pair := (contact b i k).getD 90
  -- At contact the first pair (zero radius twice) is equality for every normal.
  let q := (if pair < 90 then ms.extract 1 ms.size else ms).map (·.apply s)
  let pos ← normal views q pair 1
  let neg ← normal views q pair (-1)
  return .witness i j k pos neg

/-- Supporting lines of the outer projection, normalized to have support one. -/
def edges (n : V) : Array V := Id.run do
  let x := unit (cross n ⟨0,1,0⟩)
  let y := unit (cross n x)
  let p := (verts.map fun v => V.mk (dot x v) (dot y v) 0).qsort fun a b =>
    a.x < b.x || (a.x == b.x && a.y < b.y)
  let h := chain p ++ chain p.reverse
  let mut out := #[]
  for i in [:h.size] do
    let a := h[i]!
    let v := sub h[(i+1)%h.size]! a
    out := out.push ((sub (x.scale v.y) (y.scale v.x)).scale (1/(a.x*v.y-a.y*v.x)))
  return out

def score (lines : Array V) (p : V) : Float :=
  lines.foldl (fun s w => max s (dot w p)) 0 - 1

/-- Maximum support violation relative to the support of the outer shadow. -/
public def probe (root : Nat) (x : Array Float) : Except String (Float × Nat × Nat) := do
  if root >= 12 || x.size != 5 then throw "expected root 0–11 and five coordinates"
  let b := rootBox root
  let bounds := axes b
  for i in [:5] do
    let a := bounds[i]!
    if !x[i]!.isFinite || x[i]! < a.c - a.h || x[i]! > a.c + a.h then
      throw s!"coordinate {i} outside [{a.c - a.h}, {a.c + a.h}]"
  let r := rotation b.face x[2]! x[3]! x[4]!
  let lines := edges (unit (view x[0]! x[1]!))
  let (q, d) := relative b.chart r r
  let rot := q.scale (1/d)
  let mut best := (-1e20, 0)
  for i in [:verts.size] do
    let g := score lines (rot.apply verts[i]!)
    if g > best.1 then best := (g, i)
  return (best.1, best.2, lines.size)

def leaf (b : Box) : Option Tree := Id.run do
  let a := axes b
  let r := rotation b.face a[2]!.c a[3]!.c a[4]!.c
  -- At zero radius, corners 0 through 3 coincide. Keep the last of them.
  let first := if a[4]!.c == a[4]!.h then 3 else 0
  let corners := (Array.range (8-first)).map fun i => corner b.face a (first+i)
  let views := (Array.range 4).map fun i =>
    view (a[0]!.endpoint (i/2)) (a[1]!.endpoint i)
  let n := unit (view a[0]!.c a[1]!.c)
  if let some t := exclusion b r corners views n then return some t
  let (q,d) := relative b.chart r r
  let lines := edges n
  let rot := q.scale (1/d)
  let points := verts.map fun p =>
    let v := rot.apply p
    sub v (n.scale (dot v n))
  let mut pool := #[]
  for i in [:90] do
    if i%6 >= 3 then continue
    let v := score lines points[i]!
    if v > 0 then pool := pool.push (v,i)
  if pool.isEmpty then return none
  let some ms := pairMaps b.chart corners | return none
  pool := pool.qsort fun (x,i) (y,j) => x > y || (x == y && i < j)
  for (_,i) in pool do
    if let some t := candidate b views ms i 0 0 then return some t
  if b.chart == 0 && b.c.getD 4 0 == b.h.getD 4 0 then return none
  -- Try nearby points on segments when no vertex works for the entire box.
  for (_,i) in pool[:6] do
    for j in [:90] do
      let v := sub points[j]! points[i]!
      if i == j || dot v v > 0.16 then continue
      for k in [1:5] do
        if score lines (points[i]!.add (v.scale (k.toUInt64.toFloat/8))) <= 0 then break
        if let some t := candidate b views ms i j k then return some t
  return none

def width (b : Box) (a : Array Axis) (i : Nat) : Float :=
  let u := a[0]!.c
  let d := u*u + (1-u)*(1-u)
  let w := a[i]!.h
  if i == 0 then w*0.5/d
  else if i == 1 then w*0.23*(u+a[0]!.h)/d.sqrt
  else if i == 4 then w*1.5
  else w * max 0.25 (a[4]!.c + a[4]!.h) * (if (b.face/2+i-1)%3 == 2 then 0.5 else 1)

structure Split where
  axis : Nat
  l : Option Tree
  r : Option Tree

/-- One step of look-ahead. Keep the witnesses so children never redo work. -/
def choose (b : Box) : Split := Id.run do
  let weight := width b (axes b)
  let ds := (Array.range 5).qsort fun i j => weight i > weight j || (weight i == weight j && i < j)
  let mut best : Split := ⟨ds[0]!, none, none⟩
  for d in ds do
    if weight d < weight ds[0]! / 16 then break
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
The kernel proof uses this order, lower half first. -/
public def pieceAxes (_ : Nat) : List Nat := [2,3,4,0]

public def pieceBox (r i : Nat) : Box := Id.run do
  let mut b := rootBox r
  for d in pieceAxes r, bit in [8, 4, 2, 1] do
    let (x, y) := b.split d
    b := if i &&& bit == 0 then x else y
  return b

/-- Search one sixteenth of one root box. -/
public def search (b : Box) : Except String Tree :=
  (solve b 55 16384 (leaf b)).map Prod.fst

end Cayley.Search
