module

public import Mathlib.Analysis.Complex.Circle

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.LogarithmicTranslationFourier
open Complex

@[expose] def phase (a t : ℝ) : ℂ := Real.fourierChar (a*t)

lemma continuous_phase (a : ℝ) : Continuous (phase a) := by
  change Continuous (fun t : ℝ => Complex.exp (((2*Real.pi*(a*t):ℝ):ℂ)*I))
  fun_prop

lemma norm_phase (a t : ℝ) : ‖phase a t‖ = 1 := Circle.norm_coe _

end DirichletWeylBound.LogarithmicTranslationFourier
