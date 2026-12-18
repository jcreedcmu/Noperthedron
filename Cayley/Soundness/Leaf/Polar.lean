module

public import Cayley.Soundness.Leaf.GapSound
public import Cayley.Soundness.Tree

@[expose] public section

/-!
# Two uses of the same eight-corner interpolation

With positional weights, bilinearity packs all 64 evaluations into one integer.
With nonnegative real weights, it proves the diagonal inequality everywhere.
-/
namespace Cayley.Polar
open Checker

variable {R : Type} [CommRing R]

def mix (a : R × R) (p q : Lift R) : Lift R :=
  ⟨a.1*p.w+a.2*q.w, a.1*p.x+a.2*q.x, a.1*p.y+a.2*q.y, a.1*p.z+a.2*q.z, a.1*p.r+a.2*q.r⟩

def Linear (F : Lift R → R) : Prop :=
  ∀ a p q, F (mix a p q) = a.1*F p + a.2*F q

/-- Data fixing a single support comparison. -/
structure Form where
  chart : ℕ
  S : ℤ × ℤ × ℤ
  pair : Bool
  a : Normal

def Form.eval (m : Form) (p q : Lift R) : R :=
  gapScore (· - ·) Int.cast m.a (polarImage (· - ·) Int.cast m.chart m.S m.pair p q)

theorem left (m : Form) (q : Lift R) : Linear (fun p => m.eval p q) := by
  intro a p p'
  simp only [Form.eval,gapScore,polarImage,mix]
  generalize chartMI 1 = M
  split_ifs <;> dsimp only <;> ring

theorem Form.symm (m : Form) (p q : Lift R) : m.eval p q = m.eval q p := by
  simp only [Form.eval, polarImage, mul_comm q.w p.w, mul_comm q.x p.x,
    mul_comm q.y p.y, mul_comm q.z p.z, add_comm (q.w * _) (p.w * _),
    add_right_comm _ (q.x * _) (p.x * _), add_right_comm _ (q.y * _) (p.y * _),
    add_right_comm _ (q.z * _) (p.z * _)]

theorem right (m : Form) (p : Lift R) : Linear (m.eval p) := by
  rw [show m.eval p = fun q => m.eval q p from funext (m.symm p)]
  exact left m p

/-- Low bit selects the first face coordinate, high bit the radius. -/
def cube (a b c : R × R) (p : ℕ → Lift R) : Lift R :=
  mix b (mix a (mix c (p 0) (p 4)) (mix c (p 1) (p 5)))
        (mix a (mix c (p 2) (p 6)) (mix c (p 3) (p 7)))

theorem mix_dir (a : R × R) (f : ℕ) (d x y d' x' y' u r : R) :
    mix a (liftFace f d x y u r) (liftFace f d' x' y' u r) =
      liftFace f (a.1*d+a.2*d') (a.1*x+a.2*x') (a.1*y+a.2*y') u r := by
  unfold liftFace gFace
  split_ifs <;> simp only [mix,Lift.mk.injEq] <;> repeat' first | constructor | ring1

theorem mix_rad (a : R × R) (f : ℕ) (d x y u r u' r' : R) :
    mix a (liftFace f d x y u r) (liftFace f d x y u' r') =
      liftFace f d x y (a.1*u+a.2*u') (a.1*r+a.2*r') := by
  simp only [liftFace,mix,Lift.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

def edge (b : Box) (i bit : ℕ) : ℤ :=
  if bit % 2 = 0 then b.c.getD i 0 - b.h.getD i 0 else b.c.getD i 0 + b.h.getD i 0

def vertex (b : Box) (i : ℕ) : Lift ℤ :=
  liftFace b.face (p2 b.K) (edge b 2 i) (edge b 3 (i/2)) (p2 b.K) (edge b 4 (i/4))

theorem grid_cube (b : Box) (t : ℤ) :
    grid b t = cube (1,t) (1,t*t) (1,t*t*(t*t)) (vertex b) := by
  norm_num [cube,vertex,edge,grid,axis,mix_rad,mix_dir]
  congr 1 <;> ring

theorem grid_eval {F : Lift ℤ → ℤ} (h : Linear F) (b : Box) (t : ℤ) :
    F (grid b t) = ∑ i ∈ Finset.range 8, F (vertex b i) * t^i := by
  rw [grid_cube]
  unfold Linear at h
  simp only [cube,h,Finset.sum_range_succ,Finset.sum_range_zero]
  ring

theorem blocks (n : ℕ) (g : ℕ → ℤ) :
    ∑ k ∈ Finset.range (8*n), g k =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range 8, g (8*j+i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,Finset.sum_range_add,ih,Finset.sum_range_succ _ n]

def entry (b : Box) (m : Form) (k : ℕ) :=
  m.eval (vertex b (k%8)) (vertex b (k/8))

theorem packed (b : Box) (m : Form) :
    m.eval (grid b (p2 PW)) (grid b (p2 (8*PW))) =
      ∑ k ∈ Finset.range 64, entry b m k * (2:ℤ)^(PW*k) := by
  rw [grid_eval (right _ _),show 64 = 8*8 by rfl,blocks]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [grid_eval (left _ _),Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [entry,show (8*j+i)%8 = i by omega,show (8*j+i)/8 = j by omega]
  simp only [p2,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,← pow_mul,← pow_add]
  congr 2
  ring

/-! ## Recover the sign of each integer entry -/

open Pack
set_option exponentiation.threshold 1024

def Within (p : Lift ℤ) (lim : ℕ) : Prop :=
  p.w.natAbs ≤ lim ∧ p.x.natAbs ≤ lim ∧ p.y.natAbs ≤ lim ∧ p.z.natAbs ≤ lim ∧ p.r.natAbs ≤ lim

private theorem mul_bound {x y : ℤ} {a b : ℕ} (hx : x.natAbs ≤ a) (hy : y.natAbs ≤ b) :
    (x * y).natAbs ≤ a * b := Int.natAbs_mul x y ▸ Nat.mul_le_mul hx hy

private theorem add_bound {x y : ℤ} {a b : ℕ} (hx : x.natAbs ≤ a) (hy : y.natAbs ≤ b) :
    (x + y).natAbs ≤ a + b := (Int.natAbs_add_le x y).trans (Nat.add_le_add hx hy)

private theorem sub_bound {x y : ℤ} {a b : ℕ} (hx : x.natAbs ≤ a) (hy : y.natAbs ≤ b) :
    (x - y).natAbs ≤ a + b := (Int.natAbs_sub_le x y).trans (Nat.add_le_add hx hy)

theorem eval_bound (m : Form) {p q : Lift ℤ} {L : ℕ} (hp : Within p L) (hq : Within q L) :
    let u : Lift ℕ := ⟨L,L,L,L,L⟩
    (m.eval p q).natAbs ≤ gapScore Nat.add Int.natAbs m.a
      (polarImage Nat.add Int.natAbs m.chart m.S m.pair u u) := by
  obtain ⟨a,b,c,d,e⟩ := hp
  obtain ⟨f,g,h,i,j⟩ := hq
  simp only [Form.eval,gapScore,polarImage,Int.cast_id]
  generalize chartMI 1 = M
  split_ifs <;> dsimp only
  all_goals
    repeat' first | apply mul_bound | apply sub_bound | apply add_bound | assumption | exact le_rfl

theorem face_bound (f : ℕ) (u x y r : ℤ) (U : ℕ)
    (hu : u.natAbs = U) (hx : x.natAbs ≤ 2*U) (hy : y.natAbs ≤ 2*U)
    (hr : r.natAbs ≤ 2*U) : Within (liftFace f u x y u r) (8*(U*U)) := by
  have dbl (a : ℤ) : (a+a).natAbs = 2*a.natAbs := by rw [← two_mul,Int.natAbs_mul]; rfl
  have h (a b : ℕ) (ha : a ≤ 2*U) (hb : b ≤ 2*U) : 2*a*b ≤ 8*(U*U) := by
    calc _ ≤ 2*(2*U)*(2*U) := by gcongr
         _ = _ := by ring
  simp only [Within,liftFace,gFace]
  split_ifs <;> simp only [Int.natAbs_mul,dbl,Int.natAbs_neg,hu] <;>
    repeat' first | constructor | apply h _ _ (by omega) (by omega) |
      exact le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))
        (h _ _ (by omega) (by omega))

theorem vertex_bound {b : Box} (hb : Inv b) (i : ℕ) :
    Within (vertex b i) (8 * 2^(2*b.K)) := by
  have h (j : Fin 5) (k : ℕ) : (edge b j k).natAbs ≤ 2*2^b.K := by
    have hm := hb.mag j
    rw [← Int.ofNat_le]
    push_cast
    simp only [edge]
    split <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (b.c.getD j 0), neg_le_abs (b.c.getD j 0), le_abs_self (b.h.getD j 0), neg_le_abs (b.h.getD j 0)]
  rw [two_mul, pow_add]
  exact face_bound _ _ _ _ _ _ rfl (h 2 _) (h 3 _) (h 4 _)

theorem sign64_eq : (sign64 : ℤ) = pack PW (fun _ => 2^(PW-1)) 64 := by decide +kernel

theorem testBit_sign64 : ∀ i < 64, sign64.testBit (PW*i+(PW-1)) = true := by decide +kernel

theorem entries {b : Box} {S : ℤ × ℤ × ℤ} {pair : Bool} {a : Normal} (hb : Inv b)
    (ok : polar (polarData b S pair) a = true) (i j : ℕ) (hi : i < 8) (hj : j < 8) :
    (0:ℤ) ≤ (Form.mk b.chart S pair a).eval (vertex b i) (vertex b j) := by
  let m := Form.mk b.chart S pair a
  simp only [polar,polarData,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at ok
  have h := signs (B := PW-1) (g := entry b m) (exempt := 0) (packed b m) sign64_eq
    (fun _ _ => (eval_bound m (vertex_bound hb _) (vertex_bound hb _)).trans_lt ok.1)
    (by rw [Nat.or_zero]; exact ok.2) (by omega : 8*j+i < 64)
    (testBit_sign64 _ (by omega)) (by simp)
  rwa [entry,show (8*j+i)%8=i by omega,show (8*j+i)/8=j by omega] at h

end Cayley.Polar
end
