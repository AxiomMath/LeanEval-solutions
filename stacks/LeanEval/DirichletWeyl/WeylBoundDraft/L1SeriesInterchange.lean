module
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.L1SeriesInterchange
open MeasureTheory Filter ENNReal
open scoped ENNReal
variable {α ι : Type*} [MeasurableSpace α] [Countable ι] {μ : Measure α}
    (f : ι→α→ℂ) (hi : ∀i,Integrable (f i) μ)
    (hs : Summable (fun i => ∫a,‖f i a‖ ∂μ))

include hi hs
omit [Countable ι] in
/-- Explicit L1 summability makes the nonnegative Tonelli mass finite. -/
lemma lintegral_mass : (∑'i,∫⁻a,‖f i a‖ₑ ∂μ)≠∞ := by
  have he (i:ι) : (∫⁻a,‖f i a‖ₑ ∂μ)=‖∫a,‖f i a‖ ∂μ‖ₑ := by
    dsimp [enorm]
    rw [lintegral_coe_eq_integral _ (hi i).norm,coe_nnreal_eq,coe_nnnorm,
      Real.norm_of_nonneg (integral_nonneg (fun a => norm_nonneg (f i a)))]
    simp only [coe_nnnorm]
  rw [funext he]
  exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hs.abs)

/-- Norms are summable almost everywhere; there is no a.e. limit assumption. -/
lemma ae_summable_norm : ∀ᵐa ∂μ,Summable (fun i => ‖f i a‖) := by
  have H := lintegral_mass f hi hs
  have hm (i:ι) : AEMeasurable (fun a => ‖f i a‖ₑ) μ := (hi i).aestronglyMeasurable.enorm
  rw [←lintegral_tsum hm] at H
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) H] with a ha
  exact tsum_enorm_ne_top_iff_summable_norm.mp ha.ne

/-- The actual nonnegative sum of norms is integrable by Tonelli. -/
lemma integrable_norm_sum : Integrable (fun a => ∑'i,‖f i a‖) μ := by
  have hm (i:ι) : AEStronglyMeasurable (fun a => ‖f i a‖) μ := (hi i).aestronglyMeasurable.norm
  refine ⟨by fun_prop,?_⟩
  have H : (∫⁻a,∑'i,‖f i a‖ₑ ∂μ)<∞ := by
    rw [lintegral_tsum (fun i => (hi i).aestronglyMeasurable.enorm)]
    exact (lintegral_mass f hi hs).lt_top
  dsimp [HasFiniteIntegral]
  convert H using 1
  apply lintegral_congr_ae
  filter_upwards [ae_summable_norm f hi hs] with a ha
  simp only [Real.enorm_eq_ofReal (tsum_nonneg (fun i => norm_nonneg (f i a)))]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun i => norm_nonneg (f i a)) ha]
  simp only [ofReal_norm]

/-- The genuine complex pointwise sum defines an L1 function. -/
lemma integrable_sum : Integrable (fun a => ∑'i,f i a) μ := by
  have hm (i:ι) := (hi i).aestronglyMeasurable
  apply (integrable_norm_sum f hi hs).mono' (by fun_prop)
  filter_upwards [ae_summable_norm f hi hs] with a ha
  exact norm_tsum_le_tsum_norm ha

/-- Exact exchange of the countable arithmetic sum and the complex integral. -/
lemma hasSum_integral : HasSum (fun i => ∫a,f i a ∂μ) (∫a,∑'i,f i a ∂μ) :=
  hasSum_integral_of_summable_integral_norm hi hs

end DirichletWeylBound.L1SeriesInterchange
