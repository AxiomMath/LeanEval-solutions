module
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.GaussianLinearMoment
open MeasureTheory Complex

lemma integrable_first {a : ℂ} (ha : 0<a.re) (b : ℂ) :
    Integrable (fun x : ℝ => (x:ℂ)*Complex.exp (-a*(x:ℂ)^2+b*(x:ℂ))) := by
  have hi := ((integrable_mul_exp_neg_mul_sq (half_pos ha)).norm).const_mul
    (Real.exp (b.re^2/(2*a.re)))
  apply hi.mono' (by fun_prop)
  apply Filter.Eventually.of_forall
  intro x
  simp only [←Complex.ofReal_pow,norm_mul,Complex.norm_real,Complex.norm_exp,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    Complex.add_re,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]
  have hc : b.re*x≤(a.re/2)*x^2+b.re^2/(2*a.re) := by
    have hh : b.re^2/(2*a.re)*(2*a.re)=b.re^2 := div_mul_cancel₀ _ (by positivity)
    nlinarith [sq_nonneg (a.re*x-b.re)]
  calc
    _≤|x| *Real.exp (b.re^2/(2*a.re)+ -(a.re/2)*x^2) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg x)
      linarith
    _=_ := by rw [Real.exp_add];ring

/-- The first moment of the genuine complex shifted Gaussian. -/
lemma first {a : ℂ} (ha : 0<a.re) (b : ℂ) :
    (∫x : ℝ,(x:ℂ)*Complex.exp (-a*(x:ℂ)^2+b*(x:ℂ)))=
      (b/(2*a))*((Real.pi:ℂ)/a)^(1/2:ℂ)*Complex.exp (b^2/(4*a)) := by
  have hi : Integrable (fun x : ℝ => Complex.exp (-a*(x:ℂ)^2+b*(x:ℂ))) := by
    simpa using integrable_cexp_quadratic ha b 0
  have hd : ∀x : ℝ,HasDerivAt (fun t : ℝ => Complex.exp (-a*(t:ℂ)^2+b*(t:ℂ)))
      (b*Complex.exp (-a*(x:ℂ)^2+b*(x:ℂ))-
        (2*a)*((x:ℂ)*Complex.exp (-a*(x:ℂ)^2+b*(x:ℂ)))) x := by
    intro x
    convert (((Complex.ofRealCLM.hasDerivAt).pow 2).const_mul (-a) |>.add
      (Complex.ofRealCLM.hasDerivAt.const_mul b)).cexp using 1 <;> dsimp
    ring
  have hh := integral_eq_zero_of_hasDerivAt_of_integrable hd
    ((hi.const_mul b).sub ((integrable_first ha b).const_mul (2*a))) hi
  rw [integral_sub (hi.const_mul b) ((integrable_first ha b).const_mul (2*a)),
    integral_const_mul,integral_const_mul] at hh
  have he : (∫x : ℝ,Complex.exp (-a*(x:ℂ)^2+b*(x:ℂ)))=
      ((Real.pi:ℂ)/a)^(1/2:ℂ)*Complex.exp (b^2/(4*a)) := by
    simpa [div_neg,neg_div] using integral_cexp_quadratic (show (-a).re<0 by simpa using ha) b 0
  rw [he] at hh
  have hn : a≠0 := by intro h;rw [h,Complex.zero_re] at ha;exact ha.false
  apply (mul_left_cancel₀ (show 2*a≠0 by exact mul_ne_zero (by norm_num) hn))
  calc
    _=b*(((Real.pi:ℂ)/a)^(1/2:ℂ)*Complex.exp (b^2/(4*a))) := by linear_combination -hh
    _=_ := by field_simp

end DirichletWeylBound.GaussianLinearMoment
