module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianMellinComplement
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace DirichletWeylBound.GaussianMellinComplement

lemma envelope_tendsto (j k : ℕ) (K : ℝ) (hj : 1 ≤ j) :
    Tendsto (envelope j k K) (cocompact ℝ) (𝓝 0) := by
  have h := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (by norm_num : (0 : ℝ) < 1/2) 0
  simp only [Real.rpow_zero,one_mul] at h
  apply squeeze_zero (envelope_nonneg j k K) (envelope_le_gaussian j k K hj)
  simpa using h.const_mul (Real.exp (((k : ℝ)+K)^2/2))

end DirichletWeylBound.GaussianMellinComplement
