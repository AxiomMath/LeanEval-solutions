module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseGaussianLogJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.TripleStationaryAllOrders

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology ContDiff FourierTransform
namespace DirichletWeylBound.TriplePhaseNormalizedLogJets
open TriplePhaseStationaryMap TriplePhaseStationaryAmplitude TriplePhaseStationaryIntegral

/-- The literal cubic stationary integral after cancelling its exact stationary phase. -/
def normalized (s : ℝ) (a : Param) (f : TriplePhaseGeometry.Vector → ℂ) (u : ℝ) : ℂ :=
  (cubicFactor s (Real.exp u) a)⁻¹ * TriplePhaseStationaryIntegral.integral s (Real.exp u) a f

/-- Phase cancellation is an identity of the actual integral, for every logarithmic scale. -/
theorem normalized_eq (s : ℝ) {a : Param} (ha : a ∈ parameterBox)
    {f : TriplePhaseGeometry.Vector → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : Function.support f ⊆ sourceBox) :
    normalized s a f = TriplePhaseGaussianLogJets.spatial s (transformedSchwartz a ha f hf hs) := by
  funext u
  rw [normalized, integral_eq ha hs]
  have hn : cubicFactor s (Real.exp u) a ≠ 0 := Complex.exp_ne_zero _
  rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  rfl

lemma contDiff_normalized {s : ℝ} (hsign : s^2=1) {a : Param} (ha : a ∈ parameterBox)
    {f : TriplePhaseGeometry.Vector → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : Function.support f ⊆ sourceBox) : ContDiff ℝ ∞ (normalized s a f) := by
  rw [normalized_eq s ha hf hs]
  exact TriplePhaseGaussianLogJets.contDiff_spatial hsign _

/-- Every logarithmic-scale derivative of the exact phase-cancelled cubic integral retains X^(-3/2). -/
theorem exists_normalized_jet_bound (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (s : ℝ), s^2=1 → ∀ (a : Param), a ∈ parameterBox →
      ∀ (f : TriplePhaseGeometry.Vector → ℂ), ContDiff ℝ ∞ f → Function.support f ⊆ sourceBox →
      ∀ (B : ℝ), 0 ≤ B → (∀ i ≤ 2*n+4, ∀ v, ‖iteratedFDeriv ℝ i f v‖ ≤ B) →
      ∀ (X : ℝ), 1 ≤ X →
        ‖iteratedFDeriv ℝ n (normalized s a f) (Real.log X)‖ ≤ C*B*X^(-3/2 : ℝ) := by
  obtain ⟨C,hC,hb⟩ := TriplePhaseGaussianLogJets.exists_spatial_jet_bound n
  obtain ⟨D,hD,hd⟩ := TripleStationaryAllOrders.exists_transformed_masses (2*n+4)
  refine ⟨C*D, mul_pos hC hD, ?_⟩
  intro s hsign a ha f hf hs B hB hmass X hX
  rw [normalized_eq s ha hf hs]
  have h := hb s hsign (transformedSchwartz a ha f hf hs) (D*B) (mul_nonneg hD.le hB)
    (hd a ha f hf hs B hB hmass) X hX
  exact h.trans_eq (by ring)

end DirichletWeylBound.TriplePhaseNormalizedLogJets
