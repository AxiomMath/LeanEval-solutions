module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortGaussianMellinCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortMellinSeparation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortGaussianMellinSeparation
open AdmissibleShortGaussianPhysical ShortMellinSeparation CubicPhaseMellin

/-- Exact extra-direction Mellin reconstruction of the actual spatially integrated Gaussian packet. -/
theorem integral_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {η : ℝ → ℂ} {a₀ a₁ σ s T Δ b Y₁ Y₂ X x u v : ℝ}
    (hη : ContDiff ℝ ∞ η) (ha₀ : 0<a₀) (heta : Function.support η ⊆ Icc a₀ a₁)
    (hs : s^2=1) (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hb : |b| ≤ T) (hX : 0<X)
    (hx : 0<x) (huv : u<v) (hinterval : ∀ w∈uIcc u v, w≠0) (P : ℝ) (a : Fin 3 → ℝ) :
    (∫ w in u..v, phaseProfile η P (x*CoshResidualPhase.shape w)*
      (ShortPacketIdentity.centerPhase (-1) b w*physical χ j l m σ s T Δ b Y₁ Y₂ X a w)) =
      ∫ y : ℝ, character x y*
        AdmissibleShortGaussianMellinCoefficient.coefficient χ j l m η P σ s T Δ b Y₁ Y₂ X y u v a := by
  have hn := (contDiff_physical χ j l m σ hs hΔ hDT hb hX Y₁ Y₂ a).continuous
  have hg : Continuous (fun w => ShortPacketIdentity.centerPhase (-1) b w*
      physical χ j l m σ s T Δ b Y₁ Y₂ X a w) := by
    apply Continuous.mul _ hn
    unfold ShortPacketIdentity.centerPhase
    fun_prop
  have hi : Integrable (fun w => ShortPacketIdentity.centerPhase (-1) b w*
      physical χ j l m σ s T Δ b Y₁ Y₂ X a w) (volume.restrict (Ioc u v)) :=
    hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hv : ∀ᵐ w ∂volume.restrict (Ioc u v), w≠0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    exact hinterval w (by rw [uIcc_of_le huv.le]; exact ⟨hw.1.le,hw.2⟩)
  rw [intervalIntegral.integral_of_le huv.le,ShortMellinSeparation.integral_eq hi hη ha₀ heta hx hv P]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [AdmissibleShortGaussianMellinCoefficient.coefficient,← mul_assoc]
  congr 1
  rw [intervalIntegral.integral_of_le huv.le]
  apply integral_congr_ae
  filter_upwards [] with w
  rw [← mul_assoc,AdmissibleShortMellinSeparation.inner_factor]

/-- Literal signed residual phase with its actual dyadic cutoff is recovered exactly. -/
theorem residual_integral_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {η : ℝ → ℂ} {a₀ a₁ σ s T Δ b Y₁ Y₂ X ξ U u v : ℝ}
    (hη : ContDiff ℝ ∞ η) (ha₀ : 0<a₀) (heta : Function.support η ⊆ Icc a₀ a₁)
    (hs : s^2=1) (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hb : |b| ≤ T) (hX : 0<X)
    (hξ : 0<ξ) (hU : 0<U) (huv : u<v) (hinterval : ∀ w∈uIcc u v, w≠0) (a : Fin 3 → ℝ) :
    (∫ w in u..v, (η ((ξ/U)*CoshResidualPhase.shape w)*CoshResidualPhase.factor (σ*ξ) w)*
      (ShortPacketIdentity.centerPhase (-1) b w*physical χ j l m σ s T Δ b Y₁ Y₂ X a w)) =
      ∫ y : ℝ, character (ξ/U) y*
        AdmissibleShortGaussianMellinCoefficient.coefficient χ j l m η (2*Real.pi*σ*U)
          σ s T Δ b Y₁ Y₂ X y u v a := by
  have h := integral_eq χ j l m (σ := σ) (Y₁ := Y₁) (Y₂ := Y₂) hη ha₀ heta hs hΔ hDT hb hX (div_pos hξ hU) huv hinterval
    (2*Real.pi*σ*U) a
  simpa only [AdmissibleShortMellinSeparation.cutoff_phase η σ ξ _ hU.ne'] using h

end DirichletWeylBound.AdmissibleShortGaussianMellinSeparation
