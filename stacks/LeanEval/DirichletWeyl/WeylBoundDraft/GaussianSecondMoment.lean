module
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.GaussianSecondMoment
open MeasureTheory

lemma integrable_pow {a : ℝ} (ha : 0<a) (n : ℕ) :
    Integrable (fun x : ℝ => x^n*Real.exp (-a*x^2)) := by
  simpa only [Real.rpow_natCast] using
    integrable_rpow_mul_exp_neg_mul_sq ha (show (-1:ℝ)<(n:ℝ) by exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n))

lemma second {a : ℝ} (ha : 0<a) :
    (∫x : ℝ,x^2*Real.exp (-a*x^2))=Real.sqrt (Real.pi/a)/(2*a) := by
  have hd : ∀x : ℝ,HasDerivAt (fun t : ℝ => t*Real.exp (-a*t^2))
      (Real.exp (-a*x^2)-(2*a)*(x^2*Real.exp (-a*x^2))) x := by
    intro x
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-a*t^2))
        (Real.exp (-a*x^2) * (-a*(2*x))) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul (-a)).exp
    exact ((hasDerivAt_id' x).mul h2).congr_deriv (by ring)
  have hh := integral_eq_zero_of_hasDerivAt_of_integrable hd
    ((integrable_exp_neg_mul_sq ha).sub ((integrable_pow ha 2).const_mul (2*a)))
    (integrable_mul_exp_neg_mul_sq ha)
  rw [integral_sub (integrable_exp_neg_mul_sq ha) ((integrable_pow ha 2).const_mul (2*a)),
    integral_const_mul,integral_gaussian] at hh
  apply (eq_div_iff (by positivity : 2*a≠0)).mpr
  linarith

lemma first {a : ℝ} (ha : 0<a) : (∫x : ℝ,x*Real.exp (-a*x^2))=0 := by
  have hd : ∀x : ℝ,HasDerivAt (fun t : ℝ => Real.exp (-a*t^2))
      ((-2*a)*(x*Real.exp (-a*x^2))) x := by
    intro x
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-a*t^2))
        (Real.exp (-a*x^2) * (-a*(2*x))) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul (-a)).exp
    exact h2.congr_deriv (by ring)
  have hh := integral_eq_zero_of_hasDerivAt_of_integrable hd
    ((integrable_mul_exp_neg_mul_sq ha).const_mul (-2*a)) (integrable_exp_neg_mul_sq ha)
  rw [integral_const_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by positivity)

end DirichletWeylBound.GaussianSecondMoment
