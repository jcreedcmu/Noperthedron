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
set_option maxHeartbeats 1000000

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

theorem right (m : Form) (p : Lift R) : Linear (m.eval p) := by
  intro a q q'
  simp only [Form.eval,gapScore,polarImage,mix]
  generalize chartMI 1 = M
  split_ifs <;> dsimp only <;> ring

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

theorem ones_eq : ones64 = packN PW (fun _ => 1) 64 := by decide +kernel

theorem signs (g : ℕ → ℤ) (hg : ∀ i, (g i).natAbs < 2^(PW-1))
    (ok : let z := ∑ k ∈ Finset.range 64, g k * (2:ℤ)^(PW*k)
          let digits := (z + (Nat.shiftLeft ones64 (PW-1) : Nat)).toNat
          Nat.land (Nat.shiftRight digits (PW-1)) ones64 = ones64) :
    ∀ i < 64, 0 ≤ g i := by
  let d (i : ℕ) := (g i + p2 (PW-1)).toNat
  have hn (i : ℕ) : 0 ≤ g i + p2 (PW-1) := by
    have := hg i; unfold p2; omega
  have hd (i : ℕ) (_ : i < 64) : d i < 2^PW := by
    have := hg i
    rw [show 2^PW = 2^(PW-1)*2 by decide]
    unfold d p2
    omega
  have enc : ((∑ k ∈ Finset.range 64, g k * (2:ℤ)^(PW*k)) +
      (Nat.shiftLeft ones64 (PW-1) : Nat)).toNat = packN PW d 64 := by
    have shift (x n : ℕ) : Nat.shiftLeft x n = x * 2^n := Nat.shiftLeft_eq x n
    rw [shift,ones_eq,packN_eq_sum,Finset.sum_mul,← Int.toNat_natCast (packN PW d 64)]
    apply congrArg Int.toNat
    rw [packN_eq_sum]
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (d i : ℤ) = _ from Int.toNat_of_nonneg (hn i)]
    simp [p2]; ring
  dsimp only at ok
  rw [enc,ones_eq] at ok
  intro i hi
  have h := congrArg (fun n : ℕ => n.testBit (PW*i)) ok
  have hu : ∀ j < 64, (fun _ => 1) j < 2^PW := fun _ _ => (by decide : 1 < (2:ℕ)^PW)
  change ((packN PW d 64 >>> (PW-1)) &&& packN PW (fun _ => 1) 64).testBit (PW*i) = _ at h
  rw [Nat.testBit_land,Nat.testBit_shiftRight,testBit_packN hd,testBit_packN hu] at h
  have hw : 0 < PW := by decide
  have hy : PW*i < PW*64 := Nat.mul_lt_mul_of_pos_left hi hw
  have hj : (PW-1+PW*i)/PW = i := by unfold PW; omega
  have hk : (PW-1+PW*i)%PW = PW-1 := by unfold PW; omega
  have hm : PW*i%PW = 0 := by unfold PW; omega
  have ht := testBit_top (n := PW-1) (x := d i) (by rw [Nat.sub_add_cancel hw]; exact hd _ hi)
  simp only [hj,hk,hm,hy,decide_true,Nat.testBit_zero,ht] at h
  simp only [Bool.and_true,Bool.and_eq_true,decide_eq_true_eq] at h
  have : 2^(PW-1) ≤ d i := h.2
  unfold d p2 at this
  have : 0 < 2^(PW-1) := Nat.two_pow_pos _
  omega

theorem entries {b : Box} {S : ℤ × ℤ × ℤ} {pair : Bool} {a : Normal} (hb : Inv b)
    (ok : polar (polarData b S pair) a = true) (i j : ℕ) (hi : i < 8) (hj : j < 8) :
    (0:ℤ) ≤ (Form.mk b.chart S pair a).eval (vertex b i) (vertex b j) := by
  let m := Form.mk b.chart S pair a
  simp only [polar,polarData,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at ok
  have eq : gapScore Int.sub id a
      (polarImage Int.sub id b.chart S pair (grid b (p2 PW)) (grid b (p2 (8*PW)))) =
      ∑ k ∈ Finset.range 64, entry b m k * (2:ℤ)^(PW*k) := packed b m
  rw [eq] at ok
  have h := signs (entry b m) (fun k =>
    (eval_bound m (vertex_bound hb _) (vertex_bound hb _)).trans_lt ok.1) ok.2
    (8*j+i) (by omega)
  rwa [entry,show (8*j+i)%8=i by omega,show (8*j+i)/8=j by omega] at h

end Cayley.Polar
end
