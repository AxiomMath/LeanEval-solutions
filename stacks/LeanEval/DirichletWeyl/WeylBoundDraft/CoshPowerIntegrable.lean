module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CenteredExponentialMoments
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open MeasureTheory
namespace DirichletWeylBound.CoshPowerIntegrable

lemma exp_abs_le (v : ℝ) : Real.exp |v|≤2*Real.cosh v := by
  rw [← Real.cosh_abs,Real.cosh_eq]
  linarith [Real.exp_pos (-|v|)]

lemma bound (v : ℝ) : (Real.cosh v)^(-3/2:ℝ)≤2*Real.exp (-|v|) := by
  calc
    _ ≤ (Real.cosh v)^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le (Real.one_le_cosh v) (by norm_num)
    _ = 1/Real.cosh v := by rw [Real.rpow_neg_one,one_div]
    _ ≤ 2/Real.exp |v| := (div_le_div_iff₀ (Real.cosh_pos v) (Real.exp_pos _)).mpr (by simpa using exp_abs_le v)
    _ = _ := by rw [Real.exp_neg];ring

lemma integrable : Integrable (fun v : ℝ => (Real.cosh v)^(-3/2:ℝ)) := by
  have hi : Integrable (fun v : ℝ => 2*Real.exp (-|v|)) := by
    simpa only [CenteredExponentialMoments.base,pow_zero,mul_one] using
      (CenteredExponentialMoments.integrable_base 0).const_mul 2
  apply hi.mono' ((Real.continuous_cosh.rpow_const (fun v => Or.inl (Real.cosh_pos v).ne')).aestronglyMeasurable)
  filter_upwards [] with v
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Real.cosh_pos v).le _)]
  exact bound v

end DirichletWeylBound.CoshPowerIntegrable
