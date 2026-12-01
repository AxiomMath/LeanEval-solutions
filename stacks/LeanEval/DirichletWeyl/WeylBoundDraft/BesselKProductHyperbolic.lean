module
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKProductChange
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshBetaIntegral

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.BesselKProductHyperbolic
open Complex MeasureTheory Set

/-- The genuine double hyperbolic denominator produced by Gamma integration. -/
def kernel (mu nu s : ℂ) (p : ℝ×ℝ) : ℂ :=
  Complex.exp (mu*(p.1:ℂ)+nu*(p.2:ℂ)) * (Real.cosh p.1+Real.cosh p.2:ℂ)^(-s)

lemma cosh_sum (u v : ℝ) : Real.cosh (u+v)+Real.cosh (u-v)=2*Real.cosh u*Real.cosh v := by
  rw [Real.cosh_add,Real.cosh_sub]
  ring

lemma transformed (mu nu s : ℂ) (p : ℝ×ℝ) :
    kernel mu nu s (BesselKProductChange.change p)=
      (2:ℂ)^(-s)*CoshBetaKernel.kernel s (mu+nu) p.1 *
        CoshBetaKernel.kernel s (mu-nu) p.2 := by
  rw [kernel,BesselKProductChange.change_apply]
  dsimp only
  rw [←Complex.ofReal_add,cosh_sum]
  have htwo := CoshBetaKernel.cpow_positive (by norm_num : (0:ℝ)<2) (-s)
  norm_num only [Complex.ofReal_ofNat] at htwo
  rw [CoshBetaKernel.cpow_positive (mul_pos (mul_pos (by norm_num) (Real.cosh_pos _)) (Real.cosh_pos _)),
    Real.log_mul (mul_ne_zero (by norm_num) (Real.cosh_pos _).ne') (Real.cosh_pos _).ne',
    Real.log_mul (by norm_num) (Real.cosh_pos _).ne',htwo,
    CoshBetaKernel.kernel,CoshBetaKernel.kernel,
    CoshBetaKernel.cpow_positive (Real.cosh_pos _),CoshBetaKernel.cpow_positive (Real.cosh_pos _)]
  push_cast
  simp only [←Complex.exp_add]
  congr 1
  ring

lemma parameters {mu nu s : ℂ} (h : |mu.re|+|nu.re|<s.re) :
    |(mu+nu).re|<s.re ∧ |(mu-nu).re|<s.re := by
  constructor
  · exact (abs_add_le _ _).trans_lt h
  · exact (abs_sub _ _).trans_lt h

/-- Absolute convergence on the whole hyperbolic plane. -/
theorem integrable {mu nu s : ℂ} (h : |mu.re|+|nu.re|<s.re) :
    Integrable (kernel mu nu s) := by
  obtain ⟨hp,hm⟩ := parameters h
  apply (BesselKProductChange.integrable_iff _).mpr
  have hi := ((CoshBetaIntegral.integrable hp).mul_prod (CoshBetaIntegral.integrable hm)).const_mul ((2:ℂ)^(-s))
  simpa only [transformed,mul_assoc,Measure.volume_eq_prod] using hi

/-- The plane integral reduces to two actual cosh-beta integrals. -/
theorem integral {mu nu s : ℂ} (h : |mu.re|+|nu.re|<s.re) :
    (∫p:ℝ×ℝ,kernel mu nu s p)=
      (2:ℂ)*(2:ℂ)^(-s) *
        ((2:ℂ)^(s-1)*Gamma ((s+(mu+nu))/2)*Gamma ((s-(mu+nu))/2)/Gamma s) *
        ((2:ℂ)^(s-1)*Gamma ((s+(mu-nu))/2)*Gamma ((s-(mu-nu))/2)/Gamma s) := by
  obtain ⟨hp,hm⟩ := parameters h
  rw [BesselKProductChange.integral]
  simp_rw [transformed,mul_assoc]
  rw [integral_const_mul,Measure.volume_eq_prod,integral_prod_mul,CoshBetaIntegral.integral hp,CoshBetaIntegral.integral hm,
    Complex.real_smul]
  norm_num only [Complex.ofReal_ofNat]
  ring

end DirichletWeylBound.BesselKProductHyperbolic
