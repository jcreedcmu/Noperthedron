module

@[expose] public section

namespace Cayley

/-- Homogeneous quaternion coordinates. The checker uses only the integer operations. -/
structure Q4 (R : Type) where
  w : R
  x : R
  y : R
  z : R

namespace Q4
variable {R : Type} [Add R] [Sub R] [Mul R]

def prod (a b : Q4 R) : Q4 R :=
  ⟨a.w*b.w-a.x*b.x-a.y*b.y-a.z*b.z,
   a.w*b.x+a.x*b.w+a.y*b.z-a.z*b.y,
   a.w*b.y-a.x*b.z+a.y*b.w+a.z*b.x,
   a.w*b.z+a.x*b.y-a.y*b.x+a.z*b.w⟩

def dot (a b : Q4 R) := a.w*b.w+a.x*b.x+a.y*b.y+a.z*b.z

def sq (a : Q4 R) := a.dot a

def times (s : R) (a : Q4 R) : Q4 R := ⟨s*a.w,s*a.x,s*a.y,s*a.z⟩

def base (tau : Bool) : Q4 Int :=
  if tau then ⟨0,-5298215096,8193990033,0⟩ else ⟨10000000000,0,0,0⟩
end Q4
end Cayley

end
