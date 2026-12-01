module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPacketIdentity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory
namespace DirichletWeylBound.AdmissibleShortZeroPacketIdentity
open AdmissibleShortPacketEnvelope ShortPacketIdentity

/-- The exact corrected spectral density splits into its two real centers for every mixed AFE jet. -/
lemma spectral_split {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    (T Δ y₁ y₂ v t : ℝ) (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    AdmissibleShortCoshSpectral.spectral χ 0 l m T Δ y₁ y₂ v ((t:ℂ)*I)=
      (y₁:ℂ)^l*(y₂:ℂ)^m*(
        centerPhase (-1) T v*integrand χ 0 l m (-1) T Δ T y₁ y₂ v t+
        centerPhase (-1) (-T) v*integrand χ 0 l m (-1) T Δ (-T) y₁ y₂ v t) := by
  rw [AdmissibleShortPacketIdentity.center_mul_integrand,
    AdmissibleShortPacketIdentity.center_mul_integrand]
  have ht : -I*((t:ℂ)*I)=(t:ℂ) := by ring_nf;simp [I_sq]
  have he : ShortPacketEnvelope.phase (-1) 0 v t=Complex.exp (-2*((t:ℂ)*I)*(v:ℂ)) := by
    unfold ShortPacketEnvelope.phase
    congr 1
    push_cast
    ring
  simp only [AdmissibleShortCoshSpectral.spectral,pow_zero,one_mul,
    AdmissibleShortCoshSpectral.spectralBase_real,ht,
    GL2ComplexWeight.scaledJet_real χ 1 (by norm_num) l t hy₁,
    GL2ComplexWeight.scaledJet_real χ 2 (by norm_num) m t hy₂,he]
  rw [←AdmissibleShortPacketDensity.density_add]
  push_cast
  ring

/-- All mixed spatial AFE jets of the genuine corrected amplitude retain both centers. -/
lemma jet_two_packets {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T Δ y₁ y₂ : ℝ} (hΔ : 1≤Δ) (hDT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (v : ℝ) :
    AdmissibleShortCoshAmplitude.jet χ 0 l m T Δ y₁ y₂ v=
      centerPhase (-1) T v*normalizedJet χ 0 l m (-1) T Δ T y₁ y₂ v+
      centerPhase (-1) (-T) v*normalizedJet χ 0 l m (-1) T Δ (-T) y₁ y₂ v := by
  have hT : 0<T := by linarith
  have hp := integrable_integrand χ 0 l m (by norm_num : (-1:ℝ)^2=1) hΔ hDT
    (by rw [abs_of_pos hT]) hy₁ hy₂ v
  have hm := integrable_integrand χ 0 l m (by norm_num : (-1:ℝ)^2=1) hΔ hDT
    (by rw [abs_neg,abs_of_pos hT]) hy₁ hy₂ v
  simp only [AdmissibleShortCoshAmplitude.jet,VerticalContour.verticalIntegral,
    Complex.ofReal_zero,zero_add]
  simp_rw [spectral_split χ l m T Δ y₁ y₂ v _ hy₁ hy₂]
  rw [integral_const_mul,integral_add (hp.const_mul _) (hm.const_mul _),
    integral_const_mul,integral_const_mul]
  simp only [normalizedJet,jet]
  ring

end DirichletWeylBound.AdmissibleShortZeroPacketIdentity
