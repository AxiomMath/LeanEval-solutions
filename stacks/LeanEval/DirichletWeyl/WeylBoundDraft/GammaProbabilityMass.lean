module
public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaProbabilityFourier

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.GammaProbabilityMass
open Complex MeasureTheory Set GammaProbabilityKernel GammaProbabilityFourier
open scoped FourierTransform

/-- Total mass one follows from actual Fourier inversion, with the exact pi rescaling. -/
theorem integral {e : ℝ} (he : 0<e) : (∫v:ℝ,kappa e v)=1 := by
  have h := (integrable_cosh he).fourierInv_fourier_eq (integrable_fourier he)
    (continuous_cosh e).continuousAt (v := 0)
  rw [Real.fourierInv_eq'] at h
  simp only [inner_zero_right,mul_zero,zero_mul,Complex.ofReal_zero,Complex.exp_zero,one_smul,
    coshKernel,Real.cosh_zero,Complex.ofReal_one,Complex.one_cpow] at h
  simp_rw [fourier_cosh he] at h
  rw [integral_const_mul] at h
  rw [Measure.integral_comp_mul_left (fun v => (kappa e v:ℂ)) Real.pi] at h
  simp only [abs_inv,abs_of_pos Real.pi_pos,Complex.real_smul,Complex.ofReal_inv,
    ←mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),one_mul] at h
  exact_mod_cast h

end DirichletWeylBound.GammaProbabilityMass
