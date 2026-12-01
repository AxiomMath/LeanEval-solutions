module
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLSpectralKernel

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.KLSpectralPair
open Complex Set Filter MeasureTheory
open scoped Topology

/-- Absolute compact spectral bounds permit dominated convergence in the second spectral variable. -/
theorem tendsto_pair {a b : ℝ} (ha : 0<a) {f g : ℝ → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hfs : Function.support f⊆Icc a b)
    (hg : Continuous g) (hgc : HasCompactSupport g) (hgs : Function.support g⊆Icc a b) :
    Tendsto (fun e => ∫t:ℝ,f t*KLSpectralKernel.slice e t g) (𝓝[>] (0:ℝ))
      (𝓝 (∫t:ℝ,f t*((2:ℂ)*(KLCompactGamma.factor 0 t:ℂ)*g t))) := by
  obtain ⟨C,hC,hfactor⟩ := KLCompactGamma.exists_uniform_bound (b := b) ha
  obtain ⟨M,hM⟩ := hgc.exists_bound_of_continuousOn hg.continuousOn
  let B := max 1 M
  have hB : 0<B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hnorm (r:ℝ) : ‖g r‖≤B := by
    by_cases hr : g r=0
    · simp [hr,hB.le]
    · exact (hM r (subset_tsupport g hr)).trans (le_max_right _ _)
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖*(2*C*B))
  · filter_upwards [GammaProbabilityConcentration.eventually_parameter] with e he
    exact (hf.mul (KLSpectralKernel.continuous_slice he.1 hg hgc)).aestronglyMeasurable
  · filter_upwards [GammaProbabilityConcentration.eventually_parameter] with e he
    apply Eventually.of_forall
    intro t
    by_cases ht : f t=0
    · simp [ht]
    · rw [norm_mul]
      apply mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact KLSpectralKernel.norm_slice_le he.1 hC.le hB.le (hfs ht)
        (fun y hy => hfactor e he.1.le he.2 y hy.1 hy.2) hnorm hgs
  · exact (hf.integrable_of_hasCompactSupport hfc).norm.mul_const _
  · apply Eventually.of_forall
    intro t
    by_cases ht : f t=0
    · simp only [ht,zero_mul]
      exact tendsto_const_nhds
    · exact (KLSpectralSlice.tendsto_slice ha (ha.trans_le (hfs ht).1) hg hgc hgs).const_mul (f t)

end DirichletWeylBound.KLSpectralPair
