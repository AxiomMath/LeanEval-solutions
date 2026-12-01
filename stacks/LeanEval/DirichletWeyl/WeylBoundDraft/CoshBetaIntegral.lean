module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshBetaKernel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CoshBetaIntegral
open Complex MeasureTheory Set CoshBetaKernel

lemma parameters_positive {s a : ℂ} (h : |a.re|<s.re) :
    0<((s+a)/2).re ∧ 0<((s-a)/2).re := by
  have hp := neg_le_abs a.re
  have hm := le_abs_self a.re
  simp only [Complex.div_ofNat_re,Complex.add_re,Complex.sub_re]
  constructor <;> linarith

/-- Absolute convergence is pulled back from the actual complex beta integral. -/
theorem integrable {s a : ℂ} (h : |a.re|<s.re) : Integrable (kernel s a) := by
  obtain ⟨hp,hm⟩ := parameters_positive h
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0:ℝ)≤1)).mp
    (Complex.betaIntegral_convergent hp hm)
  have hh := (CoshBetaSubstitution.integrable_iff
    (fun t : ℝ => (t:ℂ)^((s+a)/2-1)*(1-(t:ℂ))^((s-a)/2-1))).mp hi
  simp_rw [weighted_beta] at hh
  have hc : (2:ℂ)^(1-s)≠0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc) _).mp hh

/-- Exact whole-line exponential/cosh beta integral, with its conventional power of two. -/
theorem integral {s a : ℂ} (h : |a.re|<s.re) :
    (∫ u : ℝ, kernel s a u)=(2:ℂ)^(s-1)*Gamma ((s+a)/2)*Gamma ((s-a)/2)/Gamma s := by
  obtain ⟨hp,hm⟩ := parameters_positive h
  have hb : (∫ t : ℝ in Ioo 0 1, (t:ℂ)^((s+a)/2-1)*(1-(t:ℂ))^((s-a)/2-1))=
      Complex.betaIntegral ((s+a)/2) ((s-a)/2) := by
    rw [Complex.betaIntegral,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_Ioc_eq_integral_Ioo]
  have hh := CoshBetaSubstitution.integral
    (fun t : ℝ => (t:ℂ)^((s+a)/2-1)*(1-(t:ℂ))^((s-a)/2-1))
  rw [hb] at hh
  simp_rw [weighted_beta] at hh
  rw [integral_const_mul] at hh
  have hg := Complex.betaIntegral_eq_Gamma_mul_div ((s+a)/2) ((s-a)/2) hp hm
  rw [show (s+a)/2+(s-a)/2=s by ring] at hg
  have htwo : (2:ℂ)^(s-1)*(2:ℂ)^(1-s)=1 := by
    rw [←Complex.cpow_add _ _ (by norm_num : (2:ℂ)≠0),show s-1+(1-s)=0 by ring,Complex.cpow_zero]
  calc
    _=(2:ℂ)^(s-1)*((2:ℂ)^(1-s)*(∫ u : ℝ, kernel s a u)) := by rw [←mul_assoc,htwo,one_mul]
    _=_ := by rw [←hh,hg]; ring

lemma kernel_eq_div (s a : ℂ) (u : ℝ) :
    kernel s a u=Complex.exp (a*(u:ℂ))/(Real.cosh u:ℂ)^s := by
  rw [kernel,Complex.cpow_neg,div_eq_mul_inv]

/-- The same absolute convergence statement in quotient notation. -/
theorem integrable_div {s a : ℂ} (h : |a.re|<s.re) :
    Integrable (fun u : ℝ => Complex.exp (a*(u:ℂ))/(Real.cosh u:ℂ)^s) := by
  exact (integrable h).congr (Filter.Eventually.of_forall (kernel_eq_div s a))

/-- The conventional complex exp/cosh beta identity on its full domain of absolute convergence. -/
theorem integral_div {s a : ℂ} (h : |a.re|<s.re) :
    (∫ u : ℝ, Complex.exp (a*(u:ℂ))/(Real.cosh u:ℂ)^s)=
      (2:ℂ)^(s-1)*Gamma ((s+a)/2)*Gamma ((s-a)/2)/Gamma s := by
  simpa only [kernel_eq_div] using integral h

end DirichletWeylBound.CoshBetaIntegral
