module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortGaussianIdentity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.AdmissibleShortGaussianOriginal
open AdmissibleShortGaussianParameters

/-- The literal localized Gaussian integral equals the original normalized spatial integral. -/
lemma localized_integral_eq {q : ℕ} (χ : DirichletCharacter ℂ q)
    {T Δ Y₁ Y₂ : ℝ} (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂)
    (σ u v : ℝ) (a : Fin 3 → ℝ) :
    (∫ z : TriplePhaseGeometry.Vector, TriplePhaseParameterJets.phase σ u z*
      AdmissibleShortLocalizedJets.localized χ T Δ Y₁ Y₂ v (a,z)) =
    (StationaryFrequencyCutoff.theta a:ℂ)*AdmissibleShortNormalizedJets.normalized χ T Δ Y₁ Y₂ v σ a u := by
  by_cases ht : StationaryFrequencyCutoff.theta a=0
  · simp [AdmissibleShortLocalizedJets.localized,ht]
  · have ha : a∈TriplePhaseStationaryAmplitude.parameterBox := StationaryFrequencyCutoff.support_theta ht
    have hf := AdmissibleShortSpatialAmplitude.smooth χ hΔ hDT hY₁ hY₂ v
    have hs := AdmissibleShortSpatialAmplitude.support_subset χ T Δ Y₁ Y₂ v
    change _ = (StationaryFrequencyCutoff.theta a:ℂ)*TriplePhaseNormalizedLogJets.normalized σ a
      (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v) u
    rw [TriplePhaseNormalizedLogJets.normalized_eq σ ha hf hs]
    unfold TriplePhaseGaussianLogJets.spatial
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with z
    change TriplePhaseParameterJets.phase σ u z*
        ((StationaryFrequencyCutoff.theta a:ℂ)*TriplePhaseStationaryAmplitude.transformed a
          (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v) z) =
      (StationaryFrequencyCutoff.theta a:ℂ)*
        (TriplePhaseStationaryAmplitude.transformed a (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v) z*
          TriplePhaseParameterJets.phase σ u z)
    ring

/-- Exact actual spatial phase cancellation, followed by the two corrected Gaussian packets.
The residual tanh-squared phase and both original carriers are retained. -/
theorem actual_compensated_two_packets {q : ℕ} (χ : DirichletCharacter ℂ q)
    {T Δ Y₁ Y₂ X : ℝ} (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (hX : 0<X)
    (σ v : ℝ) (a : Fin 3 → ℝ) :
    (StationaryFrequencyCutoff.theta (AdmissibleShortResidualPhase.moving a v):ℂ)*
      ((TriplePhaseStationaryIntegral.cubicFactor σ X a)⁻¹*
        TriplePhaseIntegral.integral σ (X*Real.cosh v) 1 (fun i => σ*X*a i)
          (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)) =
    CoshResidualPhase.factor (X*σ*(a 0*a 1*a 2)) v*
      (ShortPacketIdentity.centerPhase (-1) T v*
        AdmissibleShortGaussianBound.packet χ 0 0 0 σ (-1) T Δ T Y₁ Y₂
          (Real.log (X*Real.cosh v)) (parameters v a (Δ*v))+
      ShortPacketIdentity.centerPhase (-1) (-T) v*
        AdmissibleShortGaussianBound.packet χ 0 0 0 σ (-1) T Δ (-T) Y₁ Y₂
          (Real.log (X*Real.cosh v)) (parameters v a (Δ*v))) := by
  rw [AdmissibleShortResidualPhase.actual_compensated χ T Δ Y₁ Y₂ v σ hX a]
  have he := AdmissibleShortGaussianIdentity.localized_integral_two_packets χ hΔ hDT hY₁ hY₂
    σ (Real.log (X*Real.cosh v)) v a
  rw [localized_integral_eq χ hΔ hDT hY₁ hY₂] at he
  rw [← he]
  ring

end DirichletWeylBound.AdmissibleShortGaussianOriginal
