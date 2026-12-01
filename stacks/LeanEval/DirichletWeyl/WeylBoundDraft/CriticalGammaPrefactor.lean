module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import LeanEval.DirichletWeyl.WeylBoundDraft.GammaImaginaryNorm

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CriticalGammaPrefactor
open Complex

/-- Norm of the actual cusp-zero archimedean factor, with total division at zero. -/
theorem norm_sq {a : ℝ} (ha : 0<a) (t : ℝ) (z : ℂ) :
    ‖(a:ℂ)^(-((1/2:ℂ)+I*t))*(2*(Real.pi:ℂ)^((1/2:ℂ)+I*t)/
      Gamma ((1/2:ℂ)+I*t))/z‖^2 =
      4*Real.cosh (Real.pi*t)/(a*‖z‖^2) := by
  have hpow (x : ℝ) (hx : 0<x) (w : ℂ) :
      ‖(x:ℂ)^w‖^2=x^(2*w.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx,←Real.rpow_mul_natCast hx.le]
    congr 1
    ring
  rw [norm_div,norm_mul,norm_div,norm_mul,div_pow,mul_pow,div_pow,mul_pow,
    hpow a ha,hpow Real.pi Real.pi_pos,GammaImaginaryNorm.norm_sq_half]
  simp only [neg_re,add_re,div_re,one_re,mul_re,I_re,I_im,
    ofReal_re,ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
  norm_num
  rw [Real.rpow_neg_one]
  field_simp [Real.pi_ne_zero]

end DirichletWeylBound.CriticalGammaPrefactor
