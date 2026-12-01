module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortGaussianParameters
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortMovingIdentity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortGaussianIdentity
open AdmissibleShortGaussianAmplitude AdmissibleShortGaussianParameters

lemma amplitude_physical_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T b Y₁ Y₂ v : ℝ) {Δ : ℝ} (hΔ : Δ≠0) (a : Fin 3 → ℝ) (z : TriplePhaseGeometry.Vector) :
    amplitude χ j l m s T Δ b Y₁ Y₂ (parameters v a (Δ*v),z)=
      AdmissibleShortMovingPacket.packetJet χ j l m s T Δ b Y₁ Y₂ (Δ⁻¹,(a,z),Δ*v) := by
  unfold amplitude
  rw [coordinates_parameters]
  simp only [AdmissibleShortIndependentPacket.packetJet,AdmissibleShortMovingPacket.packetJet,
    AdmissibleShortIndependentGeometry.multiplier,AdmissibleShortMovingGeometry.multiplier,
    AdmissibleShortIndependentGeometry.geometry,AdmissibleShortMovingGeometry.geometry,
    AdmissibleShortIndependentGeometry.base,AdmissibleShortMovingGeometry.base,
    AdmissibleShortIndependentGeometry.inverse,AdmissibleShortMovingGeometry.inverse,
    AdmissibleShortIndependentGeometry.movingConfig,AdmissibleShortMovingGeometry.movingConfig,
    ← mul_assoc,inv_mul_cancel₀ hΔ,one_mul]

/-- Exact original two-carrier identity in the independent five-parameter amplitude. -/
lemma localized_two_amplitudes {q : ℕ} (χ : DirichletCharacter ℂ q)
    {T Δ Y₁ Y₂ : ℝ} (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂)
    (a : Fin 3 → ℝ) (z : TriplePhaseGeometry.Vector) (v : ℝ) :
    AdmissibleShortLocalizedJets.localized χ T Δ Y₁ Y₂ v (AdmissibleShortResidualPhase.moving a v,z) =
      ShortPacketIdentity.centerPhase (-1) T v*amplitude χ 0 0 0 (-1) T Δ T Y₁ Y₂ (parameters v a (Δ*v),z)+
      ShortPacketIdentity.centerPhase (-1) (-T) v*amplitude χ 0 0 0 (-1) T Δ (-T) Y₁ Y₂ (parameters v a (Δ*v),z) := by
  rw [amplitude_physical_eq χ 0 0 0 (-1) T T Y₁ Y₂ v (by linarith),
    amplitude_physical_eq χ 0 0 0 (-1) T (-T) Y₁ Y₂ v (by linarith)]
  exact AdmissibleShortMovingIdentity.localized_two_packets χ hΔ hDT hY₁ hY₂ a z v

lemma integrable_phase_amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (σ u : ℝ) {s T Δ b : ℝ} (hs : s^2=1) (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T)
    (hb : |b| ≤ T) (Y₁ Y₂ : ℝ) (p : Param) :
    Integrable (fun z : TriplePhaseGeometry.Vector => TriplePhaseParameterJets.phase σ u z*
      amplitude χ j l m s T Δ b Y₁ Y₂ (p,z)) := by
  have hf := TriplePhaseParameterJets.contDiff_integrand σ u
    (contDiff_amplitude χ j l m hs hΔ hDT hb Y₁ Y₂)
  have hc := (hf.comp ((contDiff_const (c := p)).prodMk contDiff_id)).continuous
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact TriplePhaseStationaryJets.compact_commonSupport
  intro z hz
  by_contra hn
  change TriplePhaseParameterJets.phase σ u z*amplitude χ j l m s T Δ b Y₁ Y₂ (p,z)≠0 at hz
  exact hz (by rw [amplitude_zero χ j l m s T Δ b Y₁ Y₂ p z hn,mul_zero])

/-- Spatial integration of the exact original localized amplitude gives the two actual
Gaussian packets with their original carriers and no discarded term. -/
theorem localized_integral_two_packets {q : ℕ} (χ : DirichletCharacter ℂ q)
    {T Δ Y₁ Y₂ : ℝ} (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂)
    (σ u v : ℝ) (a : Fin 3 → ℝ) :
    (∫ z : TriplePhaseGeometry.Vector, TriplePhaseParameterJets.phase σ u z*
      AdmissibleShortLocalizedJets.localized χ T Δ Y₁ Y₂ v (AdmissibleShortResidualPhase.moving a v,z)) =
      ShortPacketIdentity.centerPhase (-1) T v*
        AdmissibleShortGaussianBound.packet χ 0 0 0 σ (-1) T Δ T Y₁ Y₂ u (parameters v a (Δ*v))+
      ShortPacketIdentity.centerPhase (-1) (-T) v*
        AdmissibleShortGaussianBound.packet χ 0 0 0 σ (-1) T Δ (-T) Y₁ Y₂ u (parameters v a (Δ*v)) := by
  have hT : 0 ≤ T := by linarith
  have hplus := integrable_phase_amplitude χ 0 0 0 σ u (by norm_num : (-1:ℝ)^2=1) hΔ hDT
    (by simpa only [abs_of_nonneg hT] using le_refl T : |T| ≤ T) Y₁ Y₂ (parameters v a (Δ*v))
  have hminus := integrable_phase_amplitude χ 0 0 0 σ u (by norm_num : (-1:ℝ)^2=1) hΔ hDT
    (by simpa only [abs_neg,abs_of_nonneg hT] using le_refl T : |-T| ≤ T) Y₁ Y₂ (parameters v a (Δ*v))
  calc
    _ = ∫ z : TriplePhaseGeometry.Vector,
        ShortPacketIdentity.centerPhase (-1) T v*(TriplePhaseParameterJets.phase σ u z*
          amplitude χ 0 0 0 (-1) T Δ T Y₁ Y₂ (parameters v a (Δ*v),z))+
        ShortPacketIdentity.centerPhase (-1) (-T) v*(TriplePhaseParameterJets.phase σ u z*
          amplitude χ 0 0 0 (-1) T Δ (-T) Y₁ Y₂ (parameters v a (Δ*v),z)) := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [localized_two_amplitudes χ hΔ hDT hY₁ hY₂]
      ring
    _ = _ := by
      rw [integral_add (hplus.const_mul _) (hminus.const_mul _),integral_const_mul,integral_const_mul]
      rfl

end DirichletWeylBound.AdmissibleShortGaussianIdentity
