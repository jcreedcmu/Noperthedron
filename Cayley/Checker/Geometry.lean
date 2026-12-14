module

@[expose] public section

/-!
# Exact data for the Cayley checker

Integer approximations of `2^80 cos(2πk/15)` and `2^80 sin(2πk/15)` (for the symmetry
rotations `Rz(2πk/15)`), the half-turn `τ` data, and the paired vertices of the blown-up
charts. Mathlib-free.
-/

namespace Cayley

/-- `2^80 cos(2πk/15)`, to within 1. -/
def cosTab : Array Int := #[
  1208925819614629174706176, 1104408691135802787572491, 808929266721616466411793,
  373578623199582567987662, -126367158128905632231740, -604462909807314587353088,
  -978041533006897155340750, -1182507889921199034399455, -1182507889921199034399455,
  -978041533006897155340750, -604462909807314587353088, -126367158128905632231740,
  373578623199582567987662, 808929266721616466411793, 1104408691135802787572491]

/-- `2^80 sin(2πk/15)`, to within 1. -/
def sinTab : Array Int := #[
  0, 491714429597714652495797, 898406967232629382321357,
  1149756778461952459611063, 1202303197482784322232552, 1046960471077192669696698,
  710588767885069669736755, 251349811229323077289706, -251349811229323077289706,
  -710588767885069669736755, -1046960471077192669696698, -1202303197482784322232552,
  -1149756778461952459611063, -898406967232629382321357, -491714429597714652495797]

/-- The table entries, as integers over `2^80`. -/
def cosM (k : Nat) : Int := cosTab.getD k 0
def sinM (k : Nat) : Int := sinTab.getD k 0

/-- `2^80 Cᵢ`, rounded to integers. -/
def cTab : Nat → Int × Int × Int
  | 0 => (708575083310368564287871, 0, 979501397978893732372791)
  | 1 => (801848825678901923219191, 738284818130756748970184, 481267276890486254372654)
  | _ => (990592611655862735853342, 640514902742640119587028, 148772163457966633721405)

/-- The integer vertex with checker index `t`, over `2^160`: `(-1)^ℓ R̂z(2πk/15) Ĉᵢ`. -/
def vtxZ (t : Nat) : Int × Int × Int :=
  let c := cosM (t / 6)
  let s := sinM (t / 6)
  let p := cTab (t % 3)
  let sg : Int := if t % 6 / 3 = 0 then 1 else -1
  (sg * (c * p.1 - s * p.2.1), sg * (s * p.1 + c * p.2.1), sg * (p.2.2 * 2 ^ 80))

/-- `C3 = (x', y', ·) · 10⁻¹⁰`. -/
def c3x : Int := 8193990033
def c3y : Int := 5298215096

/-- The denominator `κ = x'² + y'²` of the half-turn `τ`. -/
def kappaTau : Int := c3x * c3x + c3y * c3y

/-- The vertex that `τ` maps vertex `j` to, for the 30 copies of `C3`. -/
def tauPair (j : Nat) : Option Nat :=
  if j % 3 = 2 then
    let k := j / 6
    let l := j % 6 / 3
    some (6 * ((15 - k) % 15) + 3 * (1 - l) + 2)
  else none

/-- The paired vertex for the blown-up charts. -/
def pairOf (chart j : Nat) : Option Nat :=
  if chart = 0 then some j else if chart = 4 then tauPair j else none

end Cayley

end
