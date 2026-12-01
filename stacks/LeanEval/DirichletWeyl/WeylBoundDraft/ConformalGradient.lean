module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Calculus.FDeriv.Comp

set_option maxSynthPendingDepth 3

noncomputable section
namespace DirichletWeylBound.ConformalGradient
open Complex

/-- The Euclidean squared gradient transforms by the squared conformal scale. -/
public theorem norm_sq_mul (L : ℂ →L[ℝ] ℂ) (a : ℂ) :
    ‖L a‖ ^ 2 + ‖L (a * I)‖ ^ 2 =
      ‖a‖ ^ 2 * (‖L 1‖ ^ 2 + ‖L I‖ ^ 2) := by
  have ha : a = a.re • (1 : ℂ) + a.im • I := by
    apply Complex.ext <;> simp
  have haI : a * I = (-a.im) • (1 : ℂ) + a.re • I := by
    apply Complex.ext <;> simp
  rw [haI]
  conv_lhs => lhs; rw [ha]
  simp only [map_add, map_smul, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, add_re, add_im, smul_re, smul_im, smul_eq_mul]
  ring

/-- Pointwise chain rule for the full Euclidean squared gradient. -/
public theorem norm_sq_comp {f m : ℂ → ℂ} {z a : ℂ}
    (hf : DifferentiableAt ℝ f (m z))
    (hm : HasFDerivAt m ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ) z) :
    ‖fderiv ℝ (f ∘ m) z 1‖ ^ 2 + ‖fderiv ℝ (f ∘ m) z I‖ ^ 2 =
      ‖a‖ ^ 2 * (‖fderiv ℝ f (m z) 1‖ ^ 2 + ‖fderiv ℝ f (m z) I‖ ^ 2) := by
  rw [fderiv_comp z hf hm.differentiableAt, hm.fderiv]
  simpa [ContinuousLinearMap.comp_apply, mul_comm] using norm_sq_mul (fderiv ℝ f (m z)) a

end DirichletWeylBound.ConformalGradient
