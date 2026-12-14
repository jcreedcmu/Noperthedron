module

public import Cayley.Soundness.Reduction.Projective
public import Cayley.Checker.Quat

@[expose] public section

/-!
# Homogeneous rotations

We never normalize a quaternion. Multiplication composes rotations and the
trace score becomes a squared scalar product after clearing denominators.
-/
namespace Cayley.Projective
open Matrix Real Noperthedron
open scoped Matrix
noncomputable section
abbrev H := Q4 ℝ

def asReal (q : Q4 ℤ) : H := ⟨q.w, q.x, q.y, q.z⟩

def base (j : Bool) := asReal (Q4.base j)
def idx (j : Bool) : ℕ := if j then 1 else 0
def liftR (r : V) : H := ⟨1,r 0,r 1,r 2⟩
def axial (k : ℕ) : H := ⟨cos (k * θ₁),0,0,sin (k * θ₁)⟩
def ray (e : Bool) (n : V) : H :=
  if e then ⟨0,n 0,n 1,n 2⟩ else ⟨1,0,0,0⟩

def numerator (q : H) : M :=
  let ⟨w,x,y,z⟩ := q
  !![w*w+x*x-y*y-z*z, 2*(x*y-w*z), 2*(x*z+w*y);
     2*(x*y+w*z), w*w-x*x+y*y-z*z, 2*(y*z-w*x);
     2*(x*z-w*y), 2*(y*z+w*x), w*w-x*x-y*y+z*z]

def Represents (q : H) (R : M) : Prop := 0 < q.sq ∧ numerator q = q.sq • R

theorem prod_sq (q r : H) : (q.prod r).sq = q.sq*r.sq := by
  simp only [Q4.sq,Q4.prod,Q4.dot]; ring

theorem numerator_prod (q r : H) : numerator (q.prod r) = numerator q * numerator r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [numerator,Q4.prod] <;> ring

theorem Represents.prod {q r : H} {Q R : M} (hq : Represents q Q) (hr : Represents r R) :
    Represents (q.prod r) (Q * R) := by
  refine ⟨by rw [prod_sq]; exact mul_pos hq.1 hr.1, ?_⟩
  rw [numerator_prod, hq.2,hr.2,prod_sq,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem Represents.score {q r : H} {Q R : M} (hq : Represents q Q) (hr : Represents r R) :
    q.sq * (r.sq * (1 + trace (Rᵀ * Q))) = 4 * (q.dot r)^2 := by
  have h : q.sq*r.sq + trace ((numerator r)ᵀ * numerator q) = 4 * (q.dot r)^2 := by
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,Fin.sum_univ_three]
    simp [numerator,Q4.sq,Q4.dot]
    ring
  rw [hq.2,hr.2,transpose_smul,smul_mul_assoc,mul_smul_comm,trace_smul,trace_smul,
    smul_eq_mul,smul_eq_mul] at h
  linear_combination h

theorem base_rep (j : Bool) : Represents (base j) (chartB (idx j)) := by
  constructor
  · cases j <;> norm_num [base,asReal,Q4.base,Q4.sq,Q4.dot]
  · ext i k
    cases j <;> fin_cases i <;> fin_cases k <;>
      norm_num [base,idx,asReal,Q4.base,Q4.sq,Q4.dot,numerator,chartB,tauR,c3xR,c3yR,kapR]

theorem lift_rep (r : V) : Represents (liftR r) (cayV r) := by
  have h : (liftR r).sq = cayleyDenom (r 0) (r 1) (r 2) := by
    simp [Q4.sq,Q4.dot,liftR,cayleyDenom,pow_two]
  have hd := cayleyDenom_ne (r 0) (r 1) (r 2)
  refine ⟨h.symm ▸ cayleyDenom_pos _ _ _, ?_⟩
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [numerator,liftR,cayV,cayleyMatrix] <;> field_simp

theorem axial_sq (k : ℕ) : (axial k).sq = 1 := by
  simpa [Q4.sq,axial,Q4.dot,pow_two] using cos_sq_add_sin_sq (k * θ₁)

theorem axial_rep (k : ℕ) : Represents (axial k) (gR (2*k)) := by
  refine ⟨by rw [axial_sq]; norm_num, ?_⟩
  rw [axial_sq,one_smul,gR_eq, Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [numerator,axial,Rz_mat,cos_two_mul',sin_two_mul,← sq,cos_sq_add_sin_sq,
      mul_assoc,mul_comm (sin (k*θ₁)) (cos (k*θ₁))]

theorem ray_rep (e : Bool) (u v : ℝ) :
    Represents (ray e (view u v)) (if e then turn (view u v) else 1) := by
  have h : 0 < view u v ⬝ᵥ view u v := by
    simp only [dotProduct,Fin.sum_univ_three,← sq]
    by_cases hu : u = 0
    · simp [view,hu]
    · change 0 < u^2 + _ + _
      positivity
  cases e
  · constructor
    · norm_num [ray,Q4.sq,Q4.dot]
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [ray,Q4.sq,Q4.dot,numerator]
  · generalize view u v = n at *
    have he : (ray true n).sq = n ⬝ᵥ n := by simp [ray,Q4.sq,Q4.dot,dotProduct,Fin.sum_univ_three]
    refine ⟨he.symm ▸ h, ?_⟩
    rw [he]
    ext i j
    simp only [ite_true, turn, Matrix.smul_apply, smul_eq_mul, of_apply,
      mul_div_cancel₀ _ h.ne']
    fin_cases i <;> fin_cases j <;>
      simp [numerator,ray,dotProduct,Fin.sum_univ_three] <;> ring

end
end Cayley.Projective
end
