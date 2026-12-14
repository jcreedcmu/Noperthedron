module

public import Cayley.Checker.Leaf
public import Cayley.Checker.Quat

@[expose] public section

namespace Cayley.Checker

/-- Check the same signed inequality at all 32 corners. -/
def both (b : Box) (i : Nat) (p : Int → Bool) : Bool :=
  let c := b.c.getD i 0
  let h := b.h.getD i 0
  p (c-h) && p (c+h)

def rayI (e : Bool) (U u v : Int) : Q4 Int :=
  if e then ⟨0,128*U*u,57*u*v,128*U*(U-u)⟩ else ⟨128*U*U,0,0,0⟩

def liftI (f : Nat) (U x y r : Int) : Q4 Int :=
  let (a,b,c) := gFace f (if f % 2 = 0 then U else -U) x y
  ⟨2*U*U,2*a*r,2*b*r,c*r⟩

def conjI (q : Q4 Int) : Q4 Int := ⟨q.w,-q.x,-q.y,-q.z⟩

/-- Move the fixed factors to the other side of the scalar product.
This leaves just a dot product for each of the eight pose corners. -/
def tester (n : Q4 Int) (j a : Bool) (k : Nat) : Q4 Int :=
  let g : Q4 Int := ⟨cosM k,0,0,sinM k⟩
  (conjI (n.prod (Q4.base j))).prod ((Q4.base a).prod (conjI g))

def corner (t : Q4 Int) (bound : Int) (neg : Bool) (f : Nat) (U x y r : Int) : Bool :=
  let d := t.dot (liftI f U x y r)
  let s := if neg then -d else d
  decide (0 < s ∧ bound < s*s)

def frame (b : Box) (j e a neg : Bool) (k : Nat) (u v : Int) : Bool :=
  let U := p2 b.K
  let n := rayI e U u v
  let m := 2*U*U*((Q4.base j).sq*p2 80 + 10^20*p2 20)
  let p := corner (tester n j a k) (n.sq * (m*m)) neg b.face U
  both b 2 fun x => both b 3 fun y => both b 4 fun r => p x y r

/-- Low bit selects the competing base, then the axial index (0–14),
the optional view half-turn, and the common sign. -/
def domain (b : Box) (code : Nat) : Bool :=
  both b 0 fun u => both b 1 fun v =>
    frame b (b.chart == 1) (decide (30 ≤ code % 60)) (code % 2 == 1) (decide (60 ≤ code))
      (code % 30 / 2) u v

end Cayley.Checker

end
