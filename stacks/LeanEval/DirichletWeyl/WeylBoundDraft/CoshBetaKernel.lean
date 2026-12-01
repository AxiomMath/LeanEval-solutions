module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshBetaSubstitution
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CoshBetaKernel
open Complex CoshBetaSubstitution

/-- The literal whole-line exponential-cosh kernel. -/
def kernel (s a : ℂ) (u : ℝ) : ℂ := Complex.exp (a*(u:ℂ))*(Real.cosh u:ℂ)^(-s)

lemma point_eq (u : ℝ) : point u=Real.exp u/(2*Real.cosh u) := by
  simp only [point,Real.sigmoid,Real.cosh_eq,Real.exp_neg,
    show 2*u=u+u by ring,Real.exp_add]
  field_simp

lemma one_sub_point (u : ℝ) : 1-point u=Real.exp (-u)/(2*Real.cosh u) := by
  have h : 1-point u=point (-u) := by
    simpa only [point,show 2*(-u)= -(2*u) by ring] using (Real.sigmoid_neg (2*u)).symm
  rw [h,point_eq,Real.cosh_neg]

lemma log_point (u : ℝ) : Real.log (point u)=u-Real.log 2-Real.log (Real.cosh u) := by
  rw [point_eq,Real.log_div (Real.exp_ne_zero _) (by positivity),Real.log_exp,
    Real.log_mul (by norm_num : (2:ℝ)≠0) (Real.cosh_pos _).ne']
  ring

lemma log_one_sub_point (u : ℝ) : Real.log (1-point u)= -u-Real.log 2-Real.log (Real.cosh u) := by
  rw [one_sub_point,Real.log_div (Real.exp_ne_zero _) (by positivity),Real.log_exp,
    Real.log_mul (by norm_num : (2:ℝ)≠0) (Real.cosh_pos _).ne']
  ring

lemma cpow_positive {x : ℝ} (hx : 0<x) (s : ℂ) :
    (x:ℂ)^s=Complex.exp ((Real.log x:ℂ)*s) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),←Complex.ofReal_log hx.le]

lemma power_product (s a : ℂ) (u : ℝ) :
    (point u:ℂ)^((s+a)/2)*((1-point u:ℝ):ℂ)^((s-a)/2)=
      (2:ℂ)^(-s)*kernel s a u := by
  rw [cpow_positive (point_pos u),cpow_positive (sub_pos.mpr (point_lt_one u))]
  unfold kernel
  have htwo := cpow_positive (by norm_num : (0:ℝ)<2) (-s)
  norm_num only [Complex.ofReal_ofNat] at htwo
  rw [htwo,cpow_positive (Real.cosh_pos u)]
  simp only [←Complex.exp_add]
  congr 1
  rw [log_point,log_one_sub_point]
  push_cast
  ring

/-- Exact positive-Jacobian pullback of the beta integrand, retaining its complex powers. -/
lemma weighted_beta (s a : ℂ) (u : ℝ) :
    (weight u:ℂ)*((point u:ℂ)^((s+a)/2-1)*(1-(point u:ℂ))^((s-a)/2-1))=
      (2:ℂ)^(1-s)*kernel s a u := by
  have ht : (point u:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (point_pos u).ne'
  have hv : ((1-point u:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr (point_lt_one u)).ne'
  have hpow (x p : ℂ) (hx : x≠0) : x*x^(p-1)=x^p := by
    calc
      _=x^(1:ℂ)*x^(p-1) := by rw [Complex.cpow_one]
      _=x^(1+(p-1)) := (Complex.cpow_add _ _ hx).symm
      _=x^p := by congr 1; ring
  have htwo : (2:ℂ)^(1-s)=2*(2:ℂ)^(-s) := by
    rw [sub_eq_add_neg,Complex.cpow_add _ _ (by norm_num : (2:ℂ)≠0),Complex.cpow_one]
  calc
    _=2*((point u:ℂ)*(point u:ℂ)^((s+a)/2-1))*
        (((1-point u:ℝ):ℂ)*((1-point u:ℝ):ℂ)^((s-a)/2-1)) := by
      simp only [weight,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_sub,Complex.ofReal_one]
      ring
    _=2*((point u:ℂ)^((s+a)/2)*((1-point u:ℝ):ℂ)^((s-a)/2)) := by
      rw [hpow _ _ ht,hpow _ _ hv]
      ring
    _=_ := by rw [power_product,htwo]; ring

end DirichletWeylBound.CoshBetaKernel
