module

public import LeanEval.DirichletWeyl.WeylBoundDraft.JointSmoothIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CompactIntegralJet
variable {H A : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [MeasurableSpace A] [BorelSpace A]
  [SecondCountableTopology A]

omit [NormedSpace ℝ A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] in
lemma compact_partial {F : H×A → ℂ} {L : Set A} (hL : IsCompact L)
    (hz : ∀z v,v∉L → F (z,v)=0) (N : ℕ) (z : H) :
    HasCompactSupport (fun v => iteratedFDeriv ℝ N (fun z => F (z,v)) z) := by
  apply HasCompactSupport.of_support_subset_isCompact hL
  intro v hv
  by_contra hn
  have he : (fun z => F (z,v))=0 := funext (fun z => hz z v hn)
  exact hv (by simp [he])

omit [SecondCountableTopology A] in
lemma integrable_partial (μ : Measure A) [IsFiniteMeasureOnCompacts μ]
    {F : H×A → ℂ} (hF : ContDiff ℝ ∞ F) {L : Set A} (hL : IsCompact L)
    (hz : ∀z v,v∉L → F (z,v)=0) (N : ℕ) (z : H) :
    Integrable (fun v => iteratedFDeriv ℝ N (fun z => F (z,v)) z) μ :=
  ((JointSmoothIntegral.contDiff_partial_jets hF N).continuous.comp
    (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport (compact_partial hL hz N z)

/-- Exact operator-valued differentiation under the integral of an actual compact smooth family. -/
theorem jet_eq (μ : Measure A) [IsFiniteMeasureOnCompacts μ]
    {F : H×A → ℂ} (hF : ContDiff ℝ ∞ F) {K : Set H} {L : Set A}
    (hK : IsCompact K) (hL : IsCompact L)
    (hz : ∀p : H×A,p∉K×ˢL → F p=0) (N : ℕ) (z : H) :
    iteratedFDeriv ℝ N (fun z => ∫v,F (z,v) ∂μ) z=
      ∫v,iteratedFDeriv ℝ N (fun z => F (z,v)) z ∂μ := by
  have h := JointSmoothIntegral.hasFTaylorSeries_integral_compact μ hF hK hL hz
  exact (h.eq_iteratedFDeriv (m := N) (by simp) z).symm

/-- A genuine pointwise majorant of the partial jets bounds the actual integral jet. -/
theorem norm_le (μ : Measure A) [IsFiniteMeasureOnCompacts μ]
    {F : H×A → ℂ} (hF : ContDiff ℝ ∞ F) {K : Set H} {L : Set A}
    (hK : IsCompact K) (hL : IsCompact L)
    (hz : ∀p : H×A,p∉K×ˢL → F p=0) (N : ℕ) (z : H)
    {B : A → ℝ} (hB : Integrable B μ)
    (hb : ∀v,‖iteratedFDeriv ℝ N (fun z => F (z,v)) z‖≤B v) :
    ‖iteratedFDeriv ℝ N (fun z => ∫v,F (z,v) ∂μ) z‖≤∫v,B v ∂μ := by
  rw [jet_eq μ hF hK hL hz N z]
  apply (norm_integral_le_integral_norm _).trans
  exact integral_mono (integrable_partial μ hF hL
    (fun z v hv => hz (z,v) (fun h => hv h.2)) N z).norm hB hb

end DirichletWeylBound.CompactIntegralJet
