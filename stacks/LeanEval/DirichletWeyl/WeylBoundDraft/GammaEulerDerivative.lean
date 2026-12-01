module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaEulerMellin

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology

namespace DirichletWeylBound.GammaEulerMellin

lemma log_exp_mellinConvergent {z : ℂ} (hz : 0 < z.re) :
    MellinConvergent (fun x => Real.log x • (Real.exp (-x) : ℂ)) z := by
  refine (mellin_hasDerivAt_of_isBigO_rpow (E := ℂ) ?_ ?_ (lt_add_one z.re) ?_ hz).1
  · exact (continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn.locallyIntegrableOn measurableSet_Ioi
  · rw [← isBigO_norm_left]
    simp_rw [norm_real, isBigO_norm_left]
    simpa only [neg_one_mul] using (isLittleO_exp_neg_mul_rpow_atTop zero_lt_one _).isBigO
  · simp_rw [neg_zero, Real.rpow_zero]
    refine isBigO_const_of_tendsto (?_ : Tendsto _ _ (𝓝 (1 : ℂ))) one_ne_zero
    rw [(by simp : (1 : ℂ) = Real.exp (-0))]
    exact (continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousWithinAt

lemma tendsto_mellin_log_cutoff {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun N : ℕ => mellin (fun x => Real.log x • (cutoff (N+1) x : ℂ)) z)
      atTop (𝓝 (mellin (fun x => Real.log x • (Real.exp (-x) : ℂ)) z)) := by
  unfold mellin
  apply tendsto_integral_of_dominated_convergence
    (fun x : ℝ => ‖(x : ℂ) ^ (z - 1) • (Real.log x • (Real.exp (-x) : ℂ))‖)
  · intro N
    exact (mellin_cutoff_hasDerivAt (Nat.succ_ne_zero N) hz).1.aestronglyMeasurable
  · exact (log_exp_mellinConvergent hz).norm
  · intro N
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards with x hx
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (cutoff_nonneg _ _)]
    gcongr
    exact cutoff_le_exp_neg (Nat.succ_ne_zero N) hx
  · apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards with x hx
    apply Filter.Tendsto.const_smul
    apply Filter.Tendsto.const_smul
    exact continuous_ofReal.continuousAt.tendsto.comp ((tendsto_cutoff x).comp (tendsto_add_atTop_nat 1))

lemma deriv_Gamma_eq_mellin {z : ℂ} (hz : 0 < z.re) :
    deriv Gamma z = mellin (fun x => Real.log x • (Real.exp (-x) : ℂ)) z := by
  have heq : Gamma =ᶠ[𝓝 z] GammaIntegral := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz] with w hw
    exact Gamma_eq_integral hw
  rw [heq.deriv_eq, (hasDerivAt_GammaIntegral hz).deriv]
  simp [mellin, smul_eq_mul, Algebra.smul_def]

lemma tendsto_deriv_GammaSeq {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun N : ℕ => deriv (fun w => GammaSeq w (N+1)) z) atTop (𝓝 (deriv Gamma z)) := by
  simp_rw [(gammaSeq_hasDerivAt (Nat.succ_ne_zero _) hz).deriv, deriv_Gamma_eq_mellin hz]
  exact tendsto_mellin_log_cutoff hz

end DirichletWeylBound.GammaEulerMellin
