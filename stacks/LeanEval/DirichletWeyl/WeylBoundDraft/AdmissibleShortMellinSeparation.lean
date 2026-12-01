module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortMellinSeparation
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortMellinCoefficient

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortMellinSeparation
open AdmissibleShortPacketEnvelope ShortMellinSeparation CubicPhaseMellin

lemma inner_factor (b y w : ℝ) :
    character (CoshResidualPhase.shape w) y*ShortPacketIdentity.centerPhase (-1) b w =
      Complex.exp ((CoshLogMellinPhase.phase (-b) y w:ℂ)*I) := by
  rw [AdmissibleShortLogMellinConsumer.carrier_factor]
  unfold character
  rw [mul_comm I]
  ring

/-- Literal corrected residual packet, reconstructed from the actual extra-direction coefficient. -/
theorem integral_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {η : ℝ → ℂ} {a d T Δ b y₁ y₂ x u v : ℝ}
    (hη : ContDiff ℝ ∞ η) (ha : 0<a) (hs : Function.support η ⊆ Icc a d)
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂)
    (hx : 0<x) (huv : u<v) (hinterval : ∀ w∈uIcc u v, w≠0) (P : ℝ) :
    (∫ w in u..v, phaseProfile η P (x*CoshResidualPhase.shape w)*
      (ShortPacketIdentity.centerPhase (-1) b w*normalizedJet χ 0 l m (-1) T Δ b y₁ y₂ w)) =
      ∫ y : ℝ, character x y*ShortMellinCoefficient.coefficient χ l m η P T Δ b y₁ y₂ y u v := by
  have hsign : (-1:ℝ)^2=1 := by norm_num
  have hn := (AdmissibleShortPacketDerivatives.smooth_normalized χ l m hsign hΔ hDT hb hy₁ hy₂).continuous
  have hg : Continuous (fun w => ShortPacketIdentity.centerPhase (-1) b w*
      normalizedJet χ 0 l m (-1) T Δ b y₁ y₂ w) := by
    apply Continuous.mul _ hn
    unfold ShortPacketIdentity.centerPhase
    fun_prop
  have hi : Integrable (fun w => ShortPacketIdentity.centerPhase (-1) b w*
      normalizedJet χ 0 l m (-1) T Δ b y₁ y₂ w) (volume.restrict (Ioc u v)) :=
    hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hv : ∀ᵐ w ∂volume.restrict (Ioc u v), w≠0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    exact hinterval w (by rw [uIcc_of_le huv.le]; exact ⟨hw.1.le,hw.2⟩)
  rw [intervalIntegral.integral_of_le huv.le,
    ShortMellinSeparation.integral_eq hi hη ha hs hx hv P]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [ShortMellinCoefficient.coefficient,← mul_assoc]
  congr 1
  rw [intervalIntegral.integral_of_le huv.le]
  apply integral_congr_ae
  filter_upwards [] with w
  rw [← mul_assoc,inner_factor]

/-- The scalar profile is exactly a cutoff of the original signed cosh residual phase. -/
lemma cutoff_phase (η : ℝ → ℂ) (s ξ w : ℝ) {U : ℝ} (hU : U≠0) :
    phaseProfile η (2*Real.pi*s*U) ((ξ/U)*CoshResidualPhase.shape w) =
      η ((ξ/U)*CoshResidualPhase.shape w)*CoshResidualPhase.factor (s*ξ) w := by
  unfold phaseProfile CoshResidualPhase.factor
  congr 3
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hU]

/-- Exact reconstruction of the original signed residual phase with its actual dyadic cutoff. -/
theorem residual_integral_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {η : ℝ → ℂ} {a d T Δ b y₁ y₂ ξ U u v : ℝ}
    (hη : ContDiff ℝ ∞ η) (ha : 0<a) (hs : Function.support η ⊆ Icc a d)
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂)
    (hξ : 0<ξ) (hU : 0<U) (huv : u<v) (hinterval : ∀ w∈uIcc u v, w≠0) (s : ℝ) :
    (∫ w in u..v, (η ((ξ/U)*CoshResidualPhase.shape w)*CoshResidualPhase.factor (s*ξ) w)*
      (ShortPacketIdentity.centerPhase (-1) b w*normalizedJet χ 0 l m (-1) T Δ b y₁ y₂ w)) =
      ∫ y : ℝ, character (ξ/U) y*
        ShortMellinCoefficient.coefficient χ l m η (2*Real.pi*s*U) T Δ b y₁ y₂ y u v := by
  have h := integral_eq χ l m hη ha hs hΔ hDT hb hy₁ hy₂ (div_pos hξ hU) huv hinterval
    (2*Real.pi*s*U)
  simpa only [cutoff_phase η s ξ _ hU.ne'] using h

end DirichletWeylBound.AdmissibleShortMellinSeparation
