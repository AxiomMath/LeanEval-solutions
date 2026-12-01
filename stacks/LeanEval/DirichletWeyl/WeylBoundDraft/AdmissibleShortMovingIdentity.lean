module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortMovingPacket
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPacketIdentity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
namespace DirichletWeylBound.AdmissibleShortMovingIdentity
open TriplePhaseStationaryAmplitude AdmissibleShortMovingGeometry AdmissibleShortMovingPacket

/-- The full original localized moving-chart amplitude is exactly the sum of its two corrected carriers. -/
theorem localized_two_packets {q : ℕ} (χ : DirichletCharacter ℂ q)
    {T Δ Y₁ Y₂ : ℝ} (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂)
    (a : Param) (z : TriplePhaseGeometry.Vector) (v : ℝ) :
    AdmissibleShortLocalizedJets.localized χ T Δ Y₁ Y₂ v (AdmissibleShortResidualPhase.moving a v,z) =
      ShortPacketIdentity.centerPhase (-1) T v*
        packetJet χ 0 0 0 (-1) T Δ T Y₁ Y₂ (Δ⁻¹,(a,z),Δ*v)+
      ShortPacketIdentity.centerPhase (-1) (-T) v*
        packetJet χ 0 0 0 (-1) T Δ (-T) Y₁ Y₂ (Δ⁻¹,(a,z),Δ*v) := by
  have hΔ0 : 0<Δ := by linarith
  have hp : movingConfig (Δ⁻¹,(a,z),Δ*v)=(AdmissibleShortResidualPhase.moving a v,z) := by
    rw [movingConfig_reciprocal,mul_div_cancel_left₀ v hΔ0.ne']
  rw [packet_zero_eq χ (-1) T Δ T hY₁ hY₂,packet_zero_eq χ (-1) T Δ (-T) hY₁ hY₂]
  simp only [AdmissibleShortMovingGeometry.multiplier,inverse,hp,mul_div_cancel_left₀ v hΔ0.ne']
  unfold AdmissibleShortLocalizedJets.localized AdmissibleShortNormalizedJets.joint
    StationaryCorrectionOperator.joint transformed AdmissibleShortSpatialAmplitude.amplitude
  rw [AdmissibleShortPacketIdentity.amplitude_two_packets χ hΔ hDT
    (mul_pos hY₁ (AdmissibleShortSpatialAmplitude.coordinate_pos 0 _))
    (mul_pos hY₂ (mul_pos (AdmissibleShortSpatialAmplitude.coordinate_pos 1 _)
      (AdmissibleShortSpatialAmplitude.coordinate_pos 2 _)))]
  simp only [AdmissibleShortPacketMixed.envelope,AdmissibleShortSpatialAmplitude.coordinate,
    RescaledMinusJets.first,RescaledMinusJets.second]
  ring

end DirichletWeylBound.AdmissibleShortMovingIdentity
