module

public import Cayley.Checker.Data

@[expose] public section

/-!
# Kronecker-packed kernel checker

A polynomial in `t₀, t₁, t₂` with every exponent `≤ 2` is stored as the integer obtained by
evaluating it at `tᵢ = 2^(W·3ⁱ)`. This is a ring homomorphism, so polynomial arithmetic is a
handful of big-integer operations.
-/

namespace Cayley.Checker

/-- Slot width in bits. -/
def PW : Nat := 288

/-- `2^PW - 1`. -/
def pM : Nat := 2 ^ PW - 1

/-- The variable `tᵢ` of layout `L3`. -/
def pX (i : Nat) : Int := ((2 ^ (PW * 3 ^ i) : Nat) : Int)

/-- Geometric sum for the three coefficients along one axis. -/
def geo3 (y : Nat) : Nat := Nat.add (Nat.add 1 y) (Nat.mul y y)

/-- One in each of the 27 slots. -/
def onesL3 : Nat :=
  Nat.mul (Nat.mul (geo3 (pX 0).toNat) (geo3 (pX 1).toNat)) (geo3 (pX 2).toNat)

/-! ### Bernstein coefficients (layout `L3`)

On `[-1,1]` the quadratic Bernstein coefficients of `a₀ + a₁t + a₂t²` are
`(a₀ − a₁ + a₂, a₀ − a₂, a₀ + a₁ + a₂)`; `baxis i` applies this along variable `i` to every
slot, and a polynomial is at least its least Bernstein coefficient. The transform works on the
offset encoding (every slot holds `coeff + 2^(PW-1)`) in `Nat` arithmetic only, which the
kernel evaluates much faster than `Int`. -/

/-- Slot indicator of the slots whose digit `i` is `0`. -/
def zL3 (i : Nat) : Nat := Nat.div onesL3 (geo3 (pX i).toNat)

/-- The Bernstein transform along variable `i` of an offset-encoded packed polynomial. -/
def baxis (i : Nat) (N : Nat) : Nat :=
  let z := zL3 i
  let sh := Nat.mul PW (3 ^ i)
  let sh2 := Nat.add sh sh
  let off : Nat := Nat.mul (2 ^ (PW - 1)) z
  let mz : Nat := Nat.mul pM z
  let n0 := Nat.land N mz
  let n1 := Nat.shiftRight (Nat.land N (Nat.shiftLeft mz sh)) sh
  let n2 := Nat.shiftRight (Nat.land N (Nat.shiftLeft mz sh2)) sh2
  Nat.add (Nat.add (Nat.sub (Nat.add n0 n2) n1) (Nat.shiftLeft (Nat.sub (Nat.add n0 off) n2) sh))
    (Nat.shiftLeft (Nat.sub (Nat.add (Nat.add n0 n1) n2) (Nat.add off off)) sh2)

/-- The Bernstein coefficients of an offset-encoded packed polynomial. -/
def bern3 (N : Nat) : Nat := baxis 2 (baxis 1 (baxis 0 N))

/-- Every Bernstein coefficient of the packed polynomial `P` is at least `m`. -/
def bernGE (P m : Int) : Bool :=
  let N : Nat := bern3 (Int.toNat (Int.add P (Nat.mul (2 ^ (PW - 1)) onesL3 : Nat)))
  let N' : Nat := Int.toNat (Int.sub (N : Int) (Int.mul (onesL3 : Int) m))
  Nat.blt m.natAbs (2 ^ 278) && Nat.beq (Nat.land (Nat.shiftRight N' (PW - 1)) onesL3) onesL3

/-- Relative rotation numerator, scaled denominator and divided displacement. -/
structure GData (R : Type) where
  b0 : R
  b1 : R
  b2 : R
  kd : R
  l0 : R
  l1 : R
  l2 : R

/-- `M_j v`; the chart at the identity needs no arithmetic. -/
def gChart {R : Type} (mul : R → R → R) (c : Int → R) (add : R → R → R) (chart : Nat)
    (y0 y1 y2 : R) : R × R × R :=
  match chart with
  | 0 => (y0, y1, y2)
  | _ =>
    let (m00, m01, m02, m10, m11, m12, m20, m21, m22) := chartMI 1
    (add (add (mul (c m00) y0) (mul (c m01) y1)) (mul (c m02) y2),
     add (add (mul (c m10) y0) (mul (c m11) y1)) (mul (c m12) y2),
     add (add (mul (c m20) y0) (mul (c m21) y1)) (mul (c m22) y2))

/-- The blow-up direction on cube face `face`, with sign entry `sg`. -/
def gFace {R : Type} (face : Nat) (sg s0 s1 : R) : R × R × R :=
  if face / 2 = 0 then (sg, s0, s1) else if face / 2 = 1 then (s1, sg, s0) else (s0, s1, sg)

/-- The gap-leaf polynomials, generic in the arithmetic (`x i` is the variable `tᵢ`), with the
box data (scale `U`, centres `cc`, radii `hh`) and the inner point as inputs. -/
def gapCore {R : Type} (add sub mul : R → R → R) (c : Int → R) (x : Fin 3 → R)
    (chart face : Nat) (U : R) (cc hh : Nat → R) (sx sy sz : R) : GData R :=
  let U2 := mul (c 2) (mul U U)
  let κ := c (chartKI chart)
  let sg : R := if face % 2 = 0 then U else sub (c 0) U
  let s0 := add (cc 2) (mul (hh 2) (x 0))
  let s1 := add (cc 3) (mul (hh 3) (x 1))
  let (cx, cy, cz) : R × R × R := gFace face sg s0 s1
  let cx := mul (c 2) cx
  let cy := mul (c 2) cy
  let ρ := add (cc 4) (mul (hh 4) (x 2))
  let ρ2 := mul ρ ρ
  let c2 := add (add (mul cx cx) (mul cy cy)) (mul cz cz)
  let cS := add (add (mul sx cx) (mul sy cy)) (mul sz cz)
  let x0 := sub (mul sz cy) (mul sy cz)
  let x1 := sub (mul sx cz) (mul sz cx)
  let x2 := sub (mul sy cx) (mul sx cy)
  let U4 := mul U2 U2
  -- N(ρc)S = S (2U²)² + (2 c(c·S) − |c|² S) ρ² + 4U² (c×S) ρ
  let nk (s cc xx : R) : R :=
    add (add (mul s U4) (mul (sub (mul (mul (c 2) cc) cS) (mul s c2)) ρ2))
      (mul (mul (mul (c 2) U2) xx) ρ)
  let (b0, b1, b2) := gChart mul c add chart (nk sx cx x0) (nk sy cy x1) (nk sz cz x2)
  let d := add U4 (mul c2 ρ2)
  -- paired inner vector 2U² (c×S) + ρ c×(c×S), over 4U³
  let k0 := sub (mul cy x2) (mul cz x1)
  let k1 := sub (mul cz x0) (mul cx x2)
  let k2 := sub (mul cx x1) (mul cy x0)
  let (l0, l1, l2) := gChart mul c add chart (add (mul U2 x0) (mul k0 ρ))
    (add (mul U2 x1) (mul k1 ρ)) (add (mul U2 x2) (mul k2 ρ))
  { b0, b1, b2, kd := mul κ d, l0, l1, l2 }

/-- The gap polynomials for one inner point. -/
def gapGen {R : Type} (add sub mul : R → R → R) (c : Int → R) (x : Fin 3 → R)
    (b : Box) (S : Int × Int × Int) : GData R :=
  gapCore add sub mul c x b.chart b.face (c (p2 b.K)) (fun i => c (b.c.getD i 0))
    (fun i => c (b.h.getD i 0)) (c S.1) (c S.2.1) (c S.2.2)

/-- The gap-leaf data in packed integers. -/
def pGapData (b : Box) (S : Int × Int × Int) : GData Int :=
  gapGen Int.add Int.sub Int.mul (fun z => z) (fun i => pX i.val) b S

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

/-- At contact bound the divided displacement. Everywhere else bound the
difference from the best stored outer score. -/
def form {R : Type} (add sub mul : R → R → R) (c : Int → R)
    (g : GData R) (a : Normal) (pair : Bool) : R :=
  let dot (x y z : R) := add (add (mul (c a.x) x) (mul (c a.y) y)) (mul (c a.z) z)
  if pair then dot g.l0 g.l1 g.l2 else sub (dot g.b0 g.b1 g.b2) (mul (c a.score) g.kd)

/-- Scale of the relative numerator. -/
def numSc (b : Box) : Int :=
  4 * (p2 b.K * p2 b.K * (p2 b.K * p2 b.K))

def scale (b : Box) (pair : Bool) : Int := if pair then 4 * p2 (3*b.K) else numSc b

def margin (b : Box) (a : Normal) (pair : Bool) : Int :=
  128 * a.err * chartKI b.chart * scale b pair

def checkNormal (b : Box) (S : Int × Int × Int) (pair : Option Nat) (a : Normal) (pos : Bool) : Bool :=
  let n := gapGen Nat.add Nat.add Nat.mul Int.natAbs (fun _ => 1) b S
  let g := pGapData b S
  (if pos then viewOK b a.x a.y a.z else viewOK b (-a.x) (-a.y) (-a.z)) &&
    (pair.isNone || pair == some a.top) && supports a pair.isSome &&
    Nat.blt (form Nat.add Nat.add Nat.mul Int.natAbs n a pair.isSome) (2 ^ 278) &&
    bernGE (form Int.add Int.sub Int.mul id g a pair.isSome) (margin b a pair.isSome)

def point (i j k : Nat) := if k = 0 then vS i else blendS i j k

def contact (b : Box) (i k : Nat) : Option Nat :=
  if k = 0 && b.c.getD 4 0 == b.h.getD 4 0 then pairOf b.chart i else none

def gap (b : Box) (i j k : Nat) (a d : Normal) : Bool :=
  Nat.blt i 90 && Nat.blt j 90 && Nat.ble k 8 &&
    checkNormal b (point i j k) (contact b i k) a true &&
    checkNormal b (point i j k) (contact b i k) d false

end Cayley.Checker

end
