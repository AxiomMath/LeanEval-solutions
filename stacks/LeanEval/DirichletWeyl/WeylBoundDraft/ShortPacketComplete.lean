module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortPacketJoint
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortPacketRescale
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortPacketSymmetry

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set Filter
open scoped Topology ContDiff
namespace DirichletWeylBound.ShortPacketComplete
open ShortPacketEnvelope ShortPacketIdentity ShortPacketJoint

/-- Both spectral centers and both cosine signs, with their exact factor 1/2. -/
def packetSum {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ) (T Δ y₁ y₂ v : ℝ) : ℂ :=
  (1/2 : ℂ)*(centerPhase 1 T v*normalizedJet χ 0 l m 1 T Δ T y₁ y₂ v+
    centerPhase (-1) T v*normalizedJet χ 0 l m (-1) T Δ T y₁ y₂ v+
    centerPhase 1 (-T) v*normalizedJet χ 0 l m 1 T Δ (-T) y₁ y₂ v+
    centerPhase (-1) (-T) v*normalizedJet χ 0 l m (-1) T Δ (-T) y₁ y₂ v)

/-- The packet identity applies to actual normalized mixed derivatives of the original amplitude. -/
theorem normalized_amplitude_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T Δ y₁ y₂ : ℝ} (hΔ : 1≤Δ) (hΔT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (v : ℝ) :
    (y₁ : ℂ)^l*(y₂ : ℂ)^m*iteratedDeriv m (fun y₂ => iteratedDeriv l
      (fun y₁ => ShortCoshAmplitude.amplitude χ T Δ y₁ y₂ v) y₁) y₂=packetSum χ l m T Δ y₁ y₂ v := by
  have h := ShortCoshMixedJets.normalized_mixed_deriv_eq χ 0 l m hΔ hΔT hy₁ hy₂ v
  simp only [iteratedDeriv_zero] at h
  rw [h]
  exact normalized_four_packets χ l m hΔ hΔT hy₁ hy₂ v

theorem amplitude_eq {q : ℕ} (χ : DirichletCharacter ℂ q)
    {T Δ y₁ y₂ : ℝ} (hΔ : 1≤Δ) (hΔT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (v : ℝ) :
    ShortCoshAmplitude.amplitude χ T Δ y₁ y₂ v=packetSum χ 0 0 T Δ y₁ y₂ v := by
  simpa only [pow_zero,one_mul,iteratedDeriv_zero] using normalized_amplitude_eq χ 0 0 hΔ hΔT hy₁ hy₂ v

theorem normalized_envelope_deriv {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b y₁ y₂ : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hΔT : Δ≤T) (hb : |b|≤T)
    (hy₁ : 0<y₁) (hy₂ : 0<y₂) (v : ℝ) :
    (y₁ : ℂ)^l*(y₂ : ℂ)^m*iteratedDeriv j (fun v => iteratedDeriv m (fun y₂ => iteratedDeriv l
      (fun y₁ => envelope χ s T Δ b y₁ y₂ v) y₁) y₂) v=normalizedJet χ j l m s T Δ b y₁ y₂ v := by
  rw [ShortPacketDerivatives.envelope_mixed_deriv χ j l m hs hΔ hΔT hb hy₁ hy₂]
  rfl

/-- Normalized parameter jets are jointly smooth functions of all three variables. -/
theorem contDiffOn_normalizedJet {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hΔT : Δ≤T) (hb : |b|≤T) :
    ContDiffOn ℝ ∞ (fun p : Domain => normalizedJet χ j l m s T Δ b p.1 p.2.1 p.2.2) region := by
  have h₁ : ContDiff ℝ ∞ (fun p : Domain => (p.1 : ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h₂ : ContDiff ℝ ∞ (fun p : Domain => (p.2.1 : ℂ)) := Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have hc : ContDiff ℝ ∞ (fun p : Domain => (p.1 : ℂ)^l*(p.2.1 : ℂ)^m) := (h₁.pow l).mul (h₂.pow m)
  exact hc.contDiffOn.mul (contDiffOn_jet χ j l m hs hΔ hΔT hb)

end DirichletWeylBound.ShortPacketComplete
