module

public import Cayley.Checker.Geometry
public import Cayley.Checker.EvalNat

@[expose] public section

/-!
# Integer data for the checker

Boxes with integer coordinates, the vertices as integers, packed support scores, and the
integer chart bases used by `Cayley.Checker.Leaf`.

Scales: box coordinates are integers over `U = 2^K`; vertices are integers over `2^80`.
-/

namespace Cayley.Checker

/-- A box with integer coordinates over `2^K`. -/
structure Box where
  chart : Nat
  face : Nat
  K : Nat
  c : List Int
  h : List Int
deriving Inhabited

/-- Round a coordinate over `2^160` to the nearest multiple of `8` over `2^80`.
The three spare bits make every eighth of a segment exactly representable. -/
def vertexCoord (x : Int) : Int := 8 * ((x + 2 ^ 82) / 2 ^ 83)

/-- The vertex at index `t`, computed from the symmetry and seed point tables. -/
def vertex (t : Nat) : Int × Int × Int :=
  let (x, y, z) := vtxZ t
  (vertexCoord x, vertexCoord y, vertexCoord z)

def vtxI : List (Int × Int × Int) := (List.range 90).map vertex

/-- Packs a list of entries into 320-bit slots, entry `t` at bits `320 t … 320 t + 319`. -/
def packT : List Nat → Nat
  | [] => 0
  | d :: l => Nat.add d (Nat.shiftLeft (packT l) 320)

/-- The slot offset of the packed vertex tables. -/
def offT : Int := Int.ofNat (2 ^ 90)

/-!
### Packed vertex tables

Slot `t` (bits `320 t … 320 t + 319`) of each table holds an entry for vertex `t`: with
`B = 2^90` and `c_t` the `x`, `y` or `z` coordinate, `tp` stores `B + c_t`, `tn` stores
`B - c_t`. The offset keeps all entries nonnegative.

`quickV` selects the sign of each coordinate table to compare one normal with
all 90 vertices at once. The guards in `supports` prevent carries between slots.

The tables are computed by `eval_nat%` when this file is elaborated, so the kernel sees
numerals. The theorems `tpx_eq` through `onesT_eq` in `Cayley/Soundness/Leaf/VertexTables.lean` relate them
to `vtxI`.
-/

def tpx : Nat := eval_nat% packT (vtxI.map fun v => (offT + v.1).toNat)
def tnx : Nat := eval_nat% packT (vtxI.map fun v => (offT - v.1).toNat)
def tpy : Nat := eval_nat% packT (vtxI.map fun v => (offT + v.2.1).toNat)
def tny : Nat := eval_nat% packT (vtxI.map fun v => (offT - v.2.1).toNat)
def tpz : Nat := eval_nat% packT (vtxI.map fun v => (offT + v.2.2).toNat)
def tnz : Nat := eval_nat% packT (vtxI.map fun v => (offT - v.2.2).toNat)

/-- One in each of the 90 slots. Multiplying by a constant puts that constant in every slot. -/
def onesT : Nat := eval_nat% packT (vtxI.map fun _ => 1)

/-- The sign bits of the packed slots, `Σ_T 2^(320 T + 319)`. -/
def signT : Nat := Nat.shiftLeft onesT 319

/-- Coordinate `t` of a packed table, `(tab >>> 320 t) mod 2^320`. -/
def slot (tab t : Nat) : Int := ((Nat.land (Nat.shiftRight tab (320 * t)) (2 ^ 320 - 1) : Nat) : Int)

/-- `2^k` as an integer. -/
def p2 (k : Nat) : Int := ((2 ^ k : Nat) : Int)

/-- The chart base `M_j` (integer entries; `B_j = M_j / κ_j`). -/
def chartMI : Nat → Int × Int × Int × Int × Int × Int × Int × Int × Int
  | 0 => (1, 0, 0, 0, 1, 0, 0, 0, 1)
  | _ => (-(c3x * c3x - c3y * c3y), -(2 * c3x * c3y), 0, -(2 * c3x * c3y), c3x * c3x - c3y * c3y, 0,
          0, 0, -kappaTau)

def chartKI : Nat → Int
  | 1 => kappaTau
  | _ => 1

end Cayley.Checker

end
