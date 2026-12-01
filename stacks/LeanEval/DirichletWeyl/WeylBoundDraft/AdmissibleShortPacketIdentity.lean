module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPacketEnvelope
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortCoshAmplitude
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortPacketIdentity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory
namespace DirichletWeylBound.AdmissibleShortPacketIdentity
open AdmissibleShortPacketDensity AdmissibleShortPacketEnvelope ShortPacketIdentity

lemma center_mul_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    (s T Δ b y₁ y₂ v t : ℝ) :
    centerPhase s b v * integrand χ 0 l m s T Δ b y₁ y₂ v t =
      (density T Δ b t : ℂ)*iteratedDeriv l (GL2AFEWeight.weight χ 1 t) y₁ *
        iteratedDeriv m (GL2AFEWeight.weight χ 2 t) y₂ * ShortPacketEnvelope.phase s 0 v t := by
  have h := ShortPacketIdentity.center_mul_integrand χ l m s T Δ b y₁ y₂ v t
  have he : integrand χ 0 l m s T Δ b y₁ y₂ v t =
      (polynomial T t : ℂ)*ShortPacketEnvelope.integrand χ 0 l m s T Δ b y₁ y₂ v t := by
    unfold integrand AdmissibleShortPacketDensity.scalar ShortPacketEnvelope.integrand
    ring
  rw [he,show centerPhase s b v*((polynomial T t:ℂ)*ShortPacketEnvelope.integrand χ 0 l m s T Δ b y₁ y₂ v t)=
    (polynomial T t:ℂ)*(centerPhase s b v*ShortPacketEnvelope.integrand χ 0 l m s T Δ b y₁ y₂ v t) by ring,h]
  unfold density
  push_cast
  ring

lemma spectral_split {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ v t : ℝ) :
    AdmissibleShortCoshSpectral.spectral χ 0 0 0 T Δ y₁ y₂ v ((t:ℂ)*I) =
      centerPhase (-1) T v*integrand χ 0 0 0 (-1) T Δ T y₁ y₂ v t+
      centerPhase (-1) (-T) v*integrand χ 0 0 0 (-1) T Δ (-T) y₁ y₂ v t := by
  rw [center_mul_integrand,center_mul_integrand]
  simp only [iteratedDeriv_zero]
  have he : ShortPacketEnvelope.phase (-1) 0 v t=Complex.exp (-2*((t:ℂ)*I)*(v:ℂ)) := by
    unfold ShortPacketEnvelope.phase
    congr 1
    push_cast
    ring
  rw [he]
  have hd := density_add T Δ t
  rw [AdmissibleShortCoshSpectral.spectral_zero_real]
  rw [show ((Δ:ℂ)*(T:ℂ))⁻¹*((t:ℂ)*(Real.tanh (Real.pi*t):ℂ)*AdmissibleShortTest.test T Δ (t:ℂ)*
      GL2AFEWeight.weight χ 1 t y₁*GL2AFEWeight.weight χ 2 t y₂)*Complex.exp (-2*((t:ℂ)*I)*(v:ℂ)) =
    (((Δ:ℂ)*(T:ℂ))⁻¹*(t:ℂ)*(Real.tanh (Real.pi*t):ℂ)*AdmissibleShortTest.test T Δ (t:ℂ))*
      GL2AFEWeight.weight χ 1 t y₁*GL2AFEWeight.weight χ 2 t y₂*Complex.exp (-2*((t:ℂ)*I)*(v:ℂ)) by ring,
    ← hd]
  push_cast
  ring

/-- Exact two-center demodulation of the literal corrected cosine amplitude.
The even spectral identity has already paired the two cosine exponentials. -/
theorem amplitude_two_packets {q : ℕ} (χ : DirichletCharacter ℂ q)
    {T Δ y₁ y₂ : ℝ} (hΔ : 1≤Δ) (hDT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (v : ℝ) :
    AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂ v =
      centerPhase (-1) T v*jet χ 0 0 0 (-1) T Δ T y₁ y₂ v+
      centerPhase (-1) (-T) v*jet χ 0 0 0 (-1) T Δ (-T) y₁ y₂ v := by
  have hT : 0<T := by linarith
  have hp := integrable_integrand χ 0 0 0 (by norm_num : (-1:ℝ)^2=1) hΔ hDT
    (by rw [abs_of_pos hT]) hy₁ hy₂ v
  have hm := integrable_integrand χ 0 0 0 (by norm_num : (-1:ℝ)^2=1) hΔ hDT
    (by rw [abs_neg,abs_of_pos hT]) hy₁ hy₂ v
  rw [AdmissibleShortCoshAmplitude.amplitude_eq_jet χ hΔ hDT hy₁ hy₂ v]
  simp only [AdmissibleShortCoshAmplitude.jet,VerticalContour.verticalIntegral,Complex.ofReal_zero,zero_add]
  simp_rw [spectral_split]
  rw [integral_add (hp.const_mul _) (hm.const_mul _),integral_const_mul,integral_const_mul]
  rfl

end DirichletWeylBound.AdmissibleShortPacketIdentity
