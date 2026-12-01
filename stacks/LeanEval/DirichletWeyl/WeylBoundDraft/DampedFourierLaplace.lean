module
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.DampedFourierLaplace
open Complex MeasureTheory
open scoped FourierTransform ComplexConjugate

/-- Exact ordinary-Fourier/Laplace conversion, retaining the shifted damping and 2π frequency. -/
theorem integral_eq (R σ t : ℝ) (g : ℝ → ℂ) :
    𝓕 (fun r : ℝ => (Real.exp (σ*(r-R)):ℂ)*g r) t =
      (Real.exp (-σ*R):ℂ)*conj (∫ r : ℝ,
        Complex.exp (((σ:ℂ)+2*Real.pi*I*(t:ℂ))*(r:ℂ))*conj (g r)) := by
  rw [Real.fourier_real_eq_integral_exp_smul,← integral_conj,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with r
  rw [smul_eq_mul,map_mul,starRingEnd_self_apply,← Complex.exp_conj,
    Complex.ofReal_exp,Complex.ofReal_exp]
  simp only [map_mul,map_add,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
  rw [← mul_assoc,← Complex.exp_add,← mul_assoc,← Complex.exp_add]
  congr 2
  push_cast
  ring

end DirichletWeylBound.DampedFourierLaplace
