module

public import Cayley.Checker.Leaf
public import Cayley.Checker.Quat

@[expose] public section

namespace Cayley.Checker

/-- Test both endpoints of a viewing coordinate. -/
def both (b : Box) (i : Nat) (p : Int → Bool) : Bool :=
  let c := b.c.getD i 0
  let h := b.h.getD i 0
  p (c-h) && p (c+h)

def rayI (e : Bool) (U u v : Int) : Q4 Int :=
  if e then ⟨0,128*U*u,57*u*v,128*U*(U-u)⟩ else ⟨128*U*U,0,0,0⟩

def conjI (q : Q4 Int) : Q4 Int := ⟨q.w,-q.x,-q.y,-q.z⟩

/-- Move the fixed factors to the other side of the scalar product.
This makes the score a linear functional of the lifted pose. -/
def tester (n : Q4 Int) (j a : Bool) (k : Nat) : Q4 Int :=
  let g : Q4 Int := ⟨cosM k,0,0,sinM k⟩
  (conjI (n.prod (Q4.base j))).prod ((Q4.base a).prod (conjI g))

/-- Minimum of a linear term on one integer interval. -/
def minTerm (b : Box) (i : Nat) (m : Int) : Int :=
  m * b.c.getD i 0 - (m.natAbs : Int) * b.h.getD i 0

/-- Coefficients in face order (fixed, first, second). The axial
coordinate is squashed by a factor of two. -/
def faceCoeffs (f : Nat) (t : Q4 Int) : Int × Int × Int :=
  if f / 2 = 0 then (2*t.x, 2*t.y, t.z)
  else if f / 2 = 1 then (2*t.y, t.z, 2*t.x) else (t.z, 2*t.x, 2*t.y)

/-- The radius is nonnegative, so minimize the direction first. -/
def poseMin (b : Box) (t : Q4 Int) : Int :=
  let U := p2 b.K
  let (a,x,y) := faceCoeffs b.face t
  let m := a * (if b.face % 2 = 0 then U else -U) + minTerm b 2 x + minTerm b 3 y
  2*U*U*t.w + minTerm b 4 m

def frame (b : Box) (j e a neg : Bool) (k : Nat) (u v : Int) : Bool :=
  let U := p2 b.K
  let n := rayI e U u v
  let m := 2*U*U*((Q4.base j).sq*p2 80 + 10^20*p2 20)
  let t := tester n j a k
  let s := poseMin b (if neg then t.times (-1) else t)
  decide (0 < s ∧ n.sq * (m*m) < s*s)

/-- Low bit selects the competing base, then the axial index (0–14),
the optional view half-turn, and the common sign. -/
def domain (b : Box) (code : Nat) : Bool :=
  both b 0 fun u => both b 1 fun v =>
    frame b (b.chart == 1) (decide (30 ≤ code % 60)) (code % 2 == 1) (decide (60 ≤ code))
      (code % 30 / 2) u v

end Cayley.Checker

end
