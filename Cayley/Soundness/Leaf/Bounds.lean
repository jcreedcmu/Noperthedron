module

public import Cayley.Soundness.Leaf.Polar
public import Cayley.Soundness.Leaf.Support

@[expose] public section

namespace Cayley.Polar
open Checker
noncomputable section

def weights (t : ℝ) := ((1-t)/2,(1+t)/2)

/-- Product of endpoint weights of total degree n with k upper endpoints. -/
def factor (a : ℝ × ℝ) (n k : ℕ) := a.1^(n-k) * a.2^k

def cornerWeight (a b c : ℝ × ℝ) (i : ℕ) :=
  factor a 1 (i%2) * factor b 1 (i/2%2) * factor c 1 (i/4%2)

def slotWeight (a b c : ℝ × ℝ) (k : ℕ) :=
  factor a 2 (k%3) * factor b 2 (k/3%3) * factor c 2 (k/9%3)

theorem cube_eval {F : Lift ℝ → ℝ} (hf : Linear F) (a b c : ℝ × ℝ) (p : ℕ → Lift ℝ) :
    F (cube a b c p) = ∑ i ∈ Finset.range 8, F (p i) * cornerWeight a b c i := by
  unfold Linear at hf
  norm_num [cube,hf,Finset.sum_range_succ,cornerWeight,factor]
  ring

/-- All corner pairs in a slot have exactly the same real weight. -/
theorem weight_mul (a b c : ℝ × ℝ) {i j : ℕ} (hi : i < 8) (hj : j < 8) :
    cornerWeight a b c i * cornerWeight a b c j = slotWeight a b c (code i + code j) := by
  have digits : ∀ i < 8, ∀ j < 8,
      (code i + code j)%3 = i%2 + j%2 ∧
      (code i + code j)/3%3 = i/2%2 + j/2%2 ∧
      (code i + code j)/9%3 = i/4%2 + j/4%2 := by decide
  have mul (x : ℝ × ℝ) (s t : ℕ) :
      factor x 2 (s%2 + t%2) = factor x 1 (s%2) * factor x 1 (t%2) := by
    unfold factor
    rw [show 2 - (s%2 + t%2) = (1 - s%2) + (1 - t%2) by omega,pow_add,pow_add]
    ring
  obtain ⟨hx,hy,hz⟩ := digits i hi j hj
  rw [slotWeight,hx,hy,hz,mul,mul,mul,cornerWeight,cornerWeight]
  ring

theorem slotWeight_nonneg {x y r : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hr : |r| ≤ 1) (k : ℕ) :
    0 ≤ slotWeight (weights x) (weights y) (weights r) k := by
  have h (t : ℝ) (ht : |t| ≤ 1) (j : ℕ) : 0 ≤ factor (weights t) 2 j := by
    rw [abs_le] at ht
    exact mul_nonneg (pow_nonneg (by simp [weights]; linarith) _)
      (pow_nonneg (by simp [weights]; linarith) _)
  exact mul_nonneg (mul_nonneg (h _ hx _) (h _ hy _)) (h _ hr _)

theorem cube_nonneg (m : Form) {x y r : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hr : |r| ≤ 1)
    (p : ℕ → Lift ℝ) (hp : ∀ k < 27, 0 ≤ coeff (fun i j => m.eval (p i) (p j)) k) :
    let q := cube (weights x) (weights y) (weights r) p
    0 ≤ m.eval q q := by
  let w := slotWeight (weights x) (weights y) (weights r)
  have h : 0 ≤ ∑ k ∈ Finset.range 27, coeff (fun i j => m.eval (p i) (p j)) k * w k :=
    Finset.sum_nonneg fun k hk => mul_nonneg (hp k (Finset.mem_range.mp hk))
      (slotWeight_nonneg hx hy hr k)
  rw [← regroup] at h
  intro q
  refine h.trans (le_of_eq ?_)
  unfold q
  rw [cube_eval (left _ _)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [cube_eval (right _ _),Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mul_assoc,mul_comm (cornerWeight _ _ _ j),weight_mul _ _ _ (Finset.mem_range.mp hi)
    (Finset.mem_range.mp hj)]

def realV (p : Lift ℤ) : Lift ℝ := ⟨p.w,p.x,p.y,p.z,p.r⟩

theorem cast_face (f : ℕ) (d x y u r : ℤ) :
    realV (liftFace f d x y u r) = liftFace f (d:ℝ) x y u r := by
  simp only [liftFace,gFace]
  split_ifs <;> simp [realV]

def atPose (r : Fin 3 → ℝ) (ρ : ℝ) : Lift ℝ := ⟨1,r 0,r 1,r 2,ρ⟩

theorem real_cube (b : Box) (t : Fin 5 → ℝ) :
    cube (weights (t 2)) (weights (t 3)) (weights (t 4)) (fun i => realV (vertex b i)) =
      mix (2*(2:ℝ)^b.K*2^b.K,0) (atPose (rOf b.face (kpt b t)) (kpt b t 4))
        (atPose (rOf b.face (kpt b t)) (kpt b t 4)) := by
  let U := (2:ℝ)^b.K
  have he :
      cube (weights (t 2)) (weights (t 3)) (weights (t 4)) (fun i => realV (vertex b i)) =
      liftFace b.face U (U*kpt b t 2) (U*kpt b t 3) U (U*kpt b t 4) := by
    norm_num [cube,vertex,edge,cast_face,mix_rad,mix_dir,weights,p2,U,kpt]
    congr 1 <;> field_simp <;> ring
  rw [he]
  change _ = mix (2*U*U,0) _ _
  generalize kpt b t = X
  simp only [liftFace,gFace,atPose,rOf,squash,faceR]
  generalize b.face/2 = m
  match m with
  | 0 | 1 | _ + 2 =>
    by_cases hs : b.face % 2 = 0 <;> simp [hs,mix] <;> repeat' first | apply And.intro | apply Or.inl | ring1

theorem cast_eval (A : Form) (p q : Lift ℤ) :
    ((A.eval p q : ℤ) : ℝ) = A.eval (realV p) (realV q) := by
  simp only [Form.eval,gapScore,polarImage,realV,Int.cast_id]
  generalize chartMI 1 = M
  split_ifs <;> simp

theorem diagonal {b : Box} {S : ℤ × ℤ × ℤ} {pair : Bool} {a : Normal} (hb : Inv b)
    (ok : polar (polarData b S pair) a = true)
    {t : Fin 5 → ℝ} (ht : ∀ i, |t i| ≤ 1) :
    let p := atPose (rOf b.face (kpt b t)) (kpt b t 4)
    0 ≤ (Form.mk b.chart S pair a).eval p p := by
  intro p
  let q := cube (weights (t 2)) (weights (t 3)) (weights (t 4)) (fun i => realV (vertex b i))
  let A := Form.mk b.chart S pair a
  have h : 0 ≤ A.eval q q := by
    apply cube_nonneg A (ht 2) (ht 3) (ht 4)
    intro k hk
    have h := Int.cast_nonneg (R := ℝ) (entries hb ok k hk)
    simpa only [coeff,entry,Int.cast_sum,Int.cast_ite,Int.cast_zero,cast_eval] using h
  unfold q at h
  rw [real_cube] at h
  have hl := left (R := ℝ) A
  have hr := right A p
  unfold Linear at hl hr
  dsimp only at hl
  rw [hl,hr] at h
  simp only [zero_mul,add_zero] at h
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h (by positivity)) (by positivity)

end
end Cayley.Polar

namespace Cayley.Projective
open Cayley.Checker Noperthedron Matrix
open scoped Matrix

variable (b : Box) (S : ℤ × ℤ × ℤ) (a : Normal)
noncomputable def weight (a : Normal) (x : V) := vec a ⬝ᵥ x

theorem weight_smul (s : ℝ) (x : V) : weight a (s • x) = s * weight a x := by
  rw [weight, dotProduct_smul, smul_eq_mul, weight]

theorem weight_sub (x y : V) : weight a (x-y) = weight a x - weight a y := dotProduct_sub _ _ _

theorem svec_eq : svec S = (2 : ℝ)^80 • sR S := by
  funext i
  simp only [sR, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem form_real (hb : Inv b) (pair : Bool) (r : V) (ρ : ℝ) :
    let p := Polar.atPose r ρ
    let D := cayleyDenom (r 0) (r 1) (r 2)
    (Polar.Form.mk b.chart S pair a).eval p p =
      kapJ b.chart * (D * (2^80 * weight a (Qm b.chart r *ᵥ sR S) -
        (if pair then 2^80 * weight a (chartB b.chart *ᵥ sR S) else (a.score:ℝ))) -
          (if pair then 2*ρ else 1) * (128*(a.err:ℝ))) := by
  intro p D
  let N := cayleyNumeratorMatrix (r 0) (r 1) (r 2)
  have he : (Polar.Form.mk b.chart S pair a).eval p p =
      weight a (chartMR b.chart *ᵥ (N *ᵥ svec S)) -
      D * (if pair then weight a (chartMR b.chart *ᵥ svec S) else kapJ b.chart*a.score) -
      (if pair then 2*ρ else 1) * (128*kapJ b.chart*a.err) := by
    generalize hj : b.chart = j
    have hlt : j < 2 := hj ▸ hb.chart
    interval_cases j <;> cases pair <;>
      simp [Polar.Form.eval,gapScore,polarImage,p,Polar.atPose,svec,N,D,cayleyNumeratorMatrix,
        cayleyDenom,kapJ,chartMR,chartMI,weight,vec,dotProduct,Fin.sum_univ_three] <;> ring
  have hn : N = D • cayV r := cayleyNumeratorMatrix_eq_denom_smul _ _ _
  rw [he]
  cases pair <;> simp only [hn,chartMR_eq _ hb.chart,svec_eq, Qm, ← mulVec_mulVec,
    smul_mulVec, mulVec_smul, weight_smul,Bool.false_eq_true,ite_false,ite_true] <;> ring

theorem gap_bound {pair : Option ℕ} {pos : Bool} (hb : Inv b)
    (ok : checkNormal b (polarData b S pair.isSome) pair a pos = true) {t : Fin 5 → ℝ} (ht : ∀ i, |t i| ≤ 1) :
    let X := kpt b t
    let r := rOf b.face X
    let D := cayleyDenom (r 0) (r 1) (r 2)
    (if pair.isSome then 2 * X 4 else 1) * (128*(a.err:ℝ)) ≤
      D * (2^80 * weight a (Qm b.chart r *ᵥ sR S) -
        (if pair.isSome then 2^80 * weight a (chartB b.chart *ᵥ sR S) else (a.score:ℝ))) := by
  simp only [checkNormal,Bool.and_eq_true] at ok
  have h := Polar.diagonal hb ok.2 ht
  dsimp only at h
  rw [form_real _ _ _ hb] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (lt_of_lt_of_le zero_lt_one (kapJ_ge _)))

end Cayley.Projective
end
