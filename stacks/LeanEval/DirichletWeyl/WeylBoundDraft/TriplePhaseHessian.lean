module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseGeometry
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.Deriv.Inv

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TriplePhaseHessian
open Real Set ProductMellin TriplePhaseGeometry
open scoped ContDiff

/-- The true Hessian coefficients on the positive orthant. -/
def hessian (s : ℝ) (x : Vector) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => (s*height x/(2*x i*x j))*(if i=j then -1 else 1)

def row (s : ℝ) (x : Vector) (i : Fin 3) : Vector →L[ℝ] ℝ :=
  ∑ j, hessian s x i j • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) j

/-- Height has the derivative obtained from the actual phase at s=1/2 and zero frequency. -/
lemma hasFDerivAt_height {x : Vector} (hx : x ∈ positive) :
    HasFDerivAt height (differential (1/2) (fun _ => 0) x) x := by
  have he : phase (1/2) (fun _ => 0) = height := by funext u; simp [phase]
  rw [← he]
  exact hasFDerivAt_phase _ _ hx

/-- Every Hessian row is the actual derivative of the corresponding gradient coordinate. -/
theorem hasFDerivAt_gradient (s : ℝ) (m : Fin 3 → ℝ) {x : Vector} (hx : x ∈ positive) (i : Fin 3) :
    HasFDerivAt (fun y => gradient s m y i) (row s x i) x := by
  let p : Vector →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i
  have hi := (hasDerivAt_inv (hx i).ne').comp_hasFDerivAt x (p.hasFDerivAt (x := x))
  have h := (((hasFDerivAt_height hx).const_mul s).mul hi).sub_const (m i)
  refine HasFDerivAt.congr_fderiv (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)) ?_
  · simp [gradient,div_eq_mul_inv,p]
  · ext v
    fin_cases i <;> simp [row,hessian,differential,gradient,p,Fin.sum_univ_succ]
    all_goals field_simp [(hx 0).ne',(hx 1).ne',(hx 2).ne']
    all_goals ring

/-- Exact determinant before using the square-root identity. -/
theorem determinant_formula (s : ℝ) (x : Vector) :
    Matrix.det (hessian s x)=s^3*(height x)^3/(2*(x 0*x 1*x 2)^2) := by
  simp [Matrix.det_fin_three,hessian,div_eq_mul_inv,mul_inv_rev,mul_pow]
  ring

/-- The Hessian is nondegenerate everywhere in the positive orthant for either phase sign. -/
theorem determinant {s : ℝ} (hs : s^2=1) {x : Vector} (hx : x ∈ positive) :
    Matrix.det (hessian s x)=s/(2*height x) := by
  rw [determinant_formula,← height_sq hx]
  have hh := (height_pos hx).ne'
  field_simp
  linear_combination s*hs

lemma determinant_ne_zero {s : ℝ} (hs : s^2=1) {x : Vector} (hx : x ∈ positive) :
    Matrix.det (hessian s x) ≠ 0 := by
  rw [determinant hs hx]
  exact div_ne_zero (sign_ne_zero hs) (mul_ne_zero (by norm_num) (height_pos hx).ne')

/-- Explicit invertible coordinates realizing the Hessian's inertia. -/
def normalBasis (x : Vector) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![x 0,x 0,x 0; x 1,x 1,-x 1; x 2,-2*x 2,0]

lemma det_normalBasis (x : Vector) : Matrix.det (normalBasis x) = -6*(x 0*x 1*x 2) := by
  simp [normalBasis,Matrix.det_fin_three]
  ring

lemma det_normalBasis_ne_zero {x : Vector} (hx : x ∈ positive) : Matrix.det (normalBasis x) ≠ 0 := by
  rw [det_normalBasis]
  exact mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (hx 0).ne' (hx 1).ne') (hx 2).ne')

/-- Congruence to a diagonal matrix proves signature (+,-- ) for s=1 and (-,++) for s=-1. -/
theorem hessian_normal_form (s : ℝ) {x : Vector} (hx : x ∈ positive) :
    (normalBasis x).transpose * hessian s x * normalBasis x =
      Matrix.diagonal ![3*s*height x/2,-6*s*height x,-2*s*height x] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_succ,normalBasis,hessian]
  all_goals field_simp [(hx 0).ne',(hx 1).ne',(hx 2).ne']
  all_goals ring

/-- The signs of the exact diagonal congruence certificate. -/
theorem normal_form_signs {x : Vector} (hx : x ∈ positive) :
    0<3*height x/2 ∧ -6*height x<0 ∧ -2*height x<0 ∧
    3*(-1)*height x/2<0 ∧ 0< -6*(-1)*height x ∧ 0< -2*(-1)*height x := by
  have h := height_pos hx
  constructor
  · positivity
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

end DirichletWeylBound.TriplePhaseHessian
