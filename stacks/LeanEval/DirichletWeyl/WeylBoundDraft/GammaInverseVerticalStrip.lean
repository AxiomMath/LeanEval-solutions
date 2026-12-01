module
public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaImaginaryNorm
public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaBetaRatio

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.GammaInverseVerticalStrip
open Complex

lemma cosh_le_exp_abs (x : ℝ) : Real.cosh x≤Real.exp |x| := by
  rw [Real.cosh_eq]
  have hp := Real.exp_le_exp.mpr (le_abs_self x)
  have hn := Real.exp_le_exp.mpr (neg_le_abs x)
  linarith

/-- The exact critical Gamma norm gives an explicit exponential bound for its reciprocal. -/
lemma inverse_half (t : ℝ) :
    ‖(Gamma ((1/2:ℂ)+I*t))⁻¹‖≤Real.exp (Real.pi*|t|) := by
  have he : 1≤Real.exp (Real.pi*|t|) := Real.one_le_exp (by positivity)
  have hc : Real.cosh (Real.pi*t)≤Real.exp (Real.pi*|t|) := by
    simpa only [abs_mul,abs_of_pos Real.pi_pos] using cosh_le_exp_abs (Real.pi*t)
  have hsq : ‖(Gamma ((1/2:ℂ)+I*t))⁻¹‖^2=Real.cosh (Real.pi*t)/Real.pi := by
    rw [norm_inv,inv_pow,GammaImaginaryNorm.norm_sq_half,inv_div]
  have hp : Real.cosh (Real.pi*t)/Real.pi≤Real.cosh (Real.pi*t) :=
    div_le_self (Real.cosh_pos _).le (by linarith [Real.two_le_pi])
  have h := hsq.le.trans (hp.trans hc)
  nlinarith [norm_nonneg ((Gamma ((1/2:ℂ)+I*t))⁻¹)]

/-- The genuine Beta integral propagates the reciprocal bound across the closed strip. -/
lemma exists_bound : ∃ C : ℝ,1≤C ∧ ∀ σ t : ℝ,1/2≤σ→σ≤2→
    ‖(Gamma ((σ:ℂ)+I*t))⁻¹‖≤C*Real.exp (Real.pi*|t|) := by
  obtain ⟨C,hC,hc⟩ := GammaBetaRatio.exists_compact_ratio_bound
  refine ⟨C,hC,?_⟩
  intro σ t hσ hσ2
  have hg : Gamma ((1/2:ℂ)+I*t)≠0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hid : (Gamma ((σ:ℂ)+I*t))⁻¹=
      (Gamma ((1/2:ℂ)+I*t)/Gamma ((σ:ℂ)+I*t))*(Gamma ((1/2:ℂ)+I*t))⁻¹ := by
    rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ hg,one_mul]
  rw [hid,norm_mul]
  have hr : ‖Gamma ((1/2:ℂ)+I*t)/Gamma ((σ:ℂ)+I*t)‖≤C := by
    simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
      hc (1/2) σ t ⟨by norm_num,by norm_num⟩ ⟨by linarith,hσ2⟩ hσ
  exact mul_le_mul hr (inverse_half t) (norm_nonneg _) (by linarith)

end DirichletWeylBound.GammaInverseVerticalStrip
