module

public import Cayley.Checker.Geometry
public import Cayley.Checker.EvalNat

@[expose] public section

/-!
# Integer data for the checker

Boxes with integer coordinates, the vertices as integers, the packed-table vertex walk, and the
integer chart bases and group elements used by `Cayley.Checker.Leaf`.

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
`B - c_t` and `ta` stores `B - |c_t|`. The offset keeps all entries nonnegative.

`quickV` in `Cayley/Checker/Leaf.lean` does arithmetic on these naturals to run the quick gap
test on all 90 vertices at once. It selects `tn` or `tp` according to a coefficient's sign and
uses `ta` for absolute-value error terms. The 320-bit spacing leaves room for intermediate
results; `pGapOK` checks bounds that prevent carries between slots.

The tables are computed by `eval_nat%` when this file is elaborated, so the kernel sees
numerals. The theorems `tpx_eq` through `onesT_eq` in `Cayley/Soundness/Leaf/VertexTables.lean` relate them
to `vtxI`.
-/

def tpx : Nat := eval_nat% packT (vtxI.map fun v => (offT + v.1).toNat)
def tnx : Nat := eval_nat% packT (vtxI.map fun v => (offT - v.1).toNat)
def tax : Nat := eval_nat% packT (vtxI.map fun v => (offT - Int.ofNat v.1.natAbs).toNat)
def tpy : Nat := eval_nat% packT (vtxI.map fun v => (offT + v.2.1).toNat)
def tny : Nat := eval_nat% packT (vtxI.map fun v => (offT - v.2.1).toNat)
def tay : Nat := eval_nat% packT (vtxI.map fun v => (offT - Int.ofNat v.2.1.natAbs).toNat)
def tpz : Nat := eval_nat% packT (vtxI.map fun v => (offT + v.2.2).toNat)
def tnz : Nat := eval_nat% packT (vtxI.map fun v => (offT - v.2.2).toNat)
def taz : Nat := eval_nat% packT (vtxI.map fun v => (offT - Int.ofNat v.2.2.natAbs).toNat)

/-- One in each of the 90 slots. Multiplying by a constant puts that constant in every slot. -/
def onesT : Nat := eval_nat% packT (vtxI.map fun _ => 1)

/-- The sign bits of the packed slots, `Σ_T 2^(320 T + 319)`. -/
def signT : Nat := Nat.shiftLeft onesT 319

/-- Coordinate `t` of a packed table, `(tab >>> 320 t) mod 2^320`. -/
def slot (tab t : Nat) : Int := ((Nat.land (Nat.shiftRight tab (320 * t)) (2 ^ 320 - 1) : Nat) : Int)

/-- Run `f` on every vertex `lo + i` (`i < n`) whose slot bit `320 i + 319` is set in `m`,
by binary splitting (`depth` bounds the recursion). -/
def vtxSplit (f : Nat → Bool) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, m => m == 0
  | depth + 1, lo, n, m =>
    if m == 0 then true
    else if n ≤ 1 then f lo
    else
      let h := n / 2
      vtxSplit f depth lo h (Nat.land m (2 ^ (320 * h) - 1)) &&
        vtxSplit f depth (lo + h) (n - h) (Nat.shiftRight m (320 * h))

/-- `2^k` as an integer. -/
def p2 (k : Nat) : Int := ((2 ^ k : Nat) : Int)

/-- The chart base `M_j` (integer entries; `B_j = M_j / κ_j`). -/
def chartMI : Nat → Int × Int × Int × Int × Int × Int × Int × Int × Int
  | 0 => (1, 0, 0, 0, 1, 0, 0, 0, 1)
  | 1 => (1, 0, 0, 0, -1, 0, 0, 0, -1)
  | 2 => (-1, 0, 0, 0, 1, 0, 0, 0, -1)
  | 3 => (-1, 0, 0, 0, -1, 0, 0, 0, 1)
  | _ => (-(c3x * c3x - c3y * c3y), -(2 * c3x * c3y), 0, -(2 * c3x * c3y), c3x * c3x - c3y * c3y, 0,
          0, 0, -kappaTau)

def chartKI : Nat → Int
  | 4 => kappaTau
  | _ => 1

/-- The paired vertex for the blown-up charts. -/
def kPair (chart j : Nat) : Option Nat := pairOf chart j

/-- `Aᵀ B` for integer matrices. -/
def mtm (A B : Int × Int × Int × Int × Int × Int × Int × Int × Int) :
    Int × Int × Int × Int × Int × Int × Int × Int × Int :=
  let (a00, a01, a02, a10, a11, a12, a20, a21, a22) := A
  let (b00, b01, b02, b10, b11, b12, b20, b21, b22) := B
  (a00 * b00 + a10 * b10 + a20 * b20, a00 * b01 + a10 * b11 + a20 * b21, a00 * b02 + a10 * b12 + a20 * b22,
   a01 * b00 + a11 * b10 + a21 * b20, a01 * b01 + a11 * b11 + a21 * b21, a01 * b02 + a11 * b12 + a21 * b22,
   a02 * b00 + a12 * b10 + a22 * b20, a02 * b01 + a12 * b11 + a22 * b21, a02 * b02 + a12 * b12 + a22 * b22)

/-- Integer matrix product. -/
def mmI (A B : Int × Int × Int × Int × Int × Int × Int × Int × Int) :
    Int × Int × Int × Int × Int × Int × Int × Int × Int :=
  let (a00, a01, a02, a10, a11, a12, a20, a21, a22) := A
  let (b00, b01, b02, b10, b11, b12, b20, b21, b22) := B
  (a00 * b00 + a01 * b10 + a02 * b20, a00 * b01 + a01 * b11 + a02 * b21, a00 * b02 + a01 * b12 + a02 * b22,
   a10 * b00 + a11 * b10 + a12 * b20, a10 * b01 + a11 * b11 + a12 * b21, a10 * b02 + a11 * b12 + a12 * b22,
   a20 * b00 + a21 * b10 + a22 * b20, a20 * b01 + a21 * b11 + a22 * b21, a20 * b02 + a21 * b12 + a22 * b22)

end Cayley.Checker

end
