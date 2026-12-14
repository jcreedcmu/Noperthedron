module

public import Cayley.Checker.Data

@[expose] public section

/-!
# Separation by a quadratic form

The gap after clearing the Cayley denominator is quadratic in (1,r,ρ).
Test its symmetric bilinear form on all pairs of lifted box corners.
-/

namespace Cayley.Checker

/-- The blow-up direction on cube face `face`, with sign entry `sg`. -/
def gFace {R : Type} (face : Nat) (sg s0 s1 : R) : R × R × R :=
  if face / 2 = 0 then (sg, s0, s1) else if face / 2 = 1 then (s1, sg, s0) else (s0, s1, sg)

/-- Vertex `s`, read from the packed tables (cheaper in the kernel than indexing `vtxI`). -/
def vS (s : Nat) : Int × Int × Int :=
  (slot tpx s - (2 ^ 90 : Nat), slot tpy s - (2 ^ 90 : Nat), slot tpz s - (2 ^ 90 : Nat))

/-- All 90 support differences, with an offset in each slot. -/
def quickV (C e00 e01 e02 : Int) : Nat :=
  let tab (e : Int) (tn tp : Nat) : Nat := Nat.mul (if 0 ≤ e then tn else tp) e.natAbs
  Nat.add (Nat.add (Nat.mul onesT C.toNat) (tab e00 tnx tpx))
    (Nat.add (tab e01 tny tpy) (tab e02 tnz tpz))

/-- The point `((8 - k) v_a + k v_c) / 8` on the segment between two vertices, exact on the vertex grid. -/
def blendS (a c k : Nat) : Int × Int × Int :=
  let A := vS a
  let C := vS c
  let m (x y : Int) : Int := Int.ediv (Int.add (Int.mul (Int.ofNat (8 - k)) x) (Int.mul (Int.ofNat k) y)) 8
  (m A.1 C.1, m A.2.1 C.2.1, m A.2.2 C.2.2)

/-- An integer normal and the index of an outer vertex maximizing its tabulated score. -/
structure Normal where
  top : Nat
  x : Int
  y : Int
  z : Int

def viewOK (b : Box) (x y z : Int) : Bool :=
  let u := b.c.getD 0 0
  let h := b.h.getD 0 0
  let v := b.c.getD 1 0
  let k := b.h.getD 1 0
  let U := p2 b.K
  let m := 128 * U * (x - z) + 57 * y * (if y < 0 then v + k else v - k)
  decide (0 < 128 * U * U * z + m * u - (m.natAbs : Int) * h)

def Normal.score (a : Normal) : Int :=
  let t := vS a.top
  a.x*t.1 + a.y*t.2.1 + a.z*t.2.2

def Normal.err (a : Normal) : Int :=
  ((a.x.natAbs + a.y.natAbs + a.z.natAbs : Nat) : Int) * p2 20

/-- The paired vertex must beat every other vertex by twice the error allowance. -/
def supports (a : Normal) (pair : Bool) : Bool :=
  let q := a.score - (if pair then 2 * a.err else 0)
  let n := (a.x.natAbs : Int) + a.y.natAbs + a.z.natAbs
  let C := p2 319 + q - p2 90 * n
  let mask := Nat.land (quickV C a.x a.y a.z) signT
  let exempt := if pair then Nat.shiftLeft 1 (320*a.top + 319) else 0
  Nat.blt a.top 90 && decide (a.err < a.score) &&
    decide (0 ≤ C) && decide (C + 2 * p2 90 * n < p2 320) &&
    Nat.beq (Nat.lor mask exempt) signT

/-- Homogeneous Cayley coordinates and the radius, with a common scale. -/
structure Lift (R : Type) where
  w : R
  x : R
  y : R
  z : R
  r : R

/-- The direction and radial factors have separate homogeneous scales. -/
def liftFace {R : Type} [Mul R] [Add R] [Neg R] (f : Nat) (d x y u r : R) : Lift R :=
  let (a,b,c) := gFace f (if f % 2 = 0 then d else -d) x y
  ⟨(d+d)*u,(a+a)*r,(b+b)*r,c*r,(d+d)*r⟩

def axis (b : Box) (i : Nat) (t : Int) :=
  let x := b.c.getD i 0
  let h := b.h.getD i 0
  (x-h) + t*(x+h)

/-- The sum of the eight lifts with weights 1,t,...,t⁷. Each axis
contributes one binary digit of the corner index. -/
def grid (b : Box) (t : Int) : Lift Int :=
  let U := p2 b.K
  let s := t*t
  let r := s*s
  liftFace b.face (U*((1+t)*(1+s))) (axis b 2 t * (1+s)) (axis b 3 s * (1+t))
    (U*(1+r)) (axis b 4 r)

def PW : Nat := 288

def ones64 : Nat := Nat.div (2^(PW*64)-1) (2^PW-1)

/-- Polarize the Cayley numerator once for both normals. At contact, subtract
the aligned point times the denominator before applying the chart. -/
@[inline] def polarImage {R : Type} [Mul R] [Add R] [OfNat R 0] (sub : R → R → R) (c : Int → R)
    (j : Nat) (S : Int × Int × Int) (pair : Bool) (p q : Lift R) : Lift R :=
  let x := c S.1
  let y := c S.2.1
  let z := c S.2.2
  let h := p.w*q.w
  let v := p.x*q.x + p.y*q.y + p.z*q.z
  let d := h + v
  let l := if pair then sub (sub h v) d else sub h v
  let f := p.x*x + p.y*y + p.z*z
  let g := q.x*x + q.y*y + q.z*z
  let a := p.w*q.x + q.w*p.x
  let b := p.w*q.y + q.w*p.y
  let e := p.w*q.z + q.w*p.z
  let X := l*x + p.x*g + q.x*f + sub (b*z) (e*y)
  let Y := l*y + p.y*g + q.y*f + sub (e*x) (a*z)
  let Z := l*z + p.z*g + q.z*f + sub (a*y) (b*x)
  let k := c (chartKI j)
  let D := if pair then 0 else k*d
  let E := c 128*k*(if pair then p.w*q.r + q.w*p.r else h)
  if j = 0 then ⟨D,X,Y,Z,E⟩ else
  let (u,v,_,_,w,_,_,_,t) := chartMI 1
  ⟨D,c u*X + c v*Y,c v*X + c w*Y,c t*Z,E⟩

def gapScore {R : Type} [Mul R] [Add R] (sub : R → R → R) (c : Int → R)
    (a : Normal) (g : Lift R) : R :=
  sub (sub (c a.x*g.x + c a.y*g.y + c a.z*g.z) (c a.score*g.w)) (c a.err*g.r)

/-- Shared between the two normals. The first lift bounds each coordinate
in each slot. The second packs the 64 ordered pairs of lifted corners. -/
structure PolarData where
  bound : Lift Nat
  value : Lift Int

def polarData (b : Box) (S : Int × Int × Int) (pair : Bool) : PolarData :=
  let L := 8 * 2^(2*b.K)
  let e : Lift Nat := ⟨L,L,L,L,L⟩
  ⟨polarImage Nat.add Int.natAbs b.chart S pair e e,
   polarImage Int.sub id b.chart S pair (grid b (p2 PW)) (grid b (p2 (8*PW)))⟩

/-- Bound the slots using absolute values, then read all signs at once. -/
def polar (g : PolarData) (a : Normal) : Bool :=
  let size := gapScore Nat.add Int.natAbs a g.bound
  let z := gapScore Int.sub id a g.value
  let digits := (z + (Nat.shiftLeft ones64 (PW-1) : Nat)).toNat
  Nat.blt size (2^(PW-1)) &&
    Nat.beq (Nat.land (Nat.shiftRight digits (PW-1)) ones64) ones64

def checkNormal (b : Box) (g : PolarData) (pair : Option Nat) (a : Normal) (pos : Bool) : Bool :=
  (if pos then viewOK b a.x a.y a.z else viewOK b (-a.x) (-a.y) (-a.z)) &&
    (pair.isNone || pair == some a.top) && supports a pair.isSome && polar g a

def point (i j k : Nat) := if k = 0 then vS i else blendS i j k

def contact (b : Box) (i k : Nat) : Option Nat :=
  if k = 0 && b.c.getD 4 0 == b.h.getD 4 0 then pairOf b.chart i else none

def gap (b : Box) (i j k : Nat) (a d : Normal) : Bool :=
  let pair := contact b i k
  let g := polarData b (point i j k) pair.isSome
  Nat.blt i 90 && Nat.blt j 90 && Nat.ble k 8 &&
    checkNormal b g pair a true && checkNormal b g pair d false

end Cayley.Checker

end
