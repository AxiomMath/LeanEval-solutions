module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransverseSpectrum
public import LeanEval.DirichletWeyl.WeylBoundDraft.TransverseAnisotropicAmplitude

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortTransverseTruncation
open AdmissibleShortTransverseGeometry AdmissibleShortTransverseTransform

/-- The actual exterior scalar spectrum, retaining its complete complex phase. -/
def tail (F : (Fin 4 → ℂ) → ℝ → ℂ) (x Y : ℝ) (zeta : Fin 4 → ℂ) : ℂ :=
  ∫y in (Icc (-Y) Y)ᶜ, ShortMellinSeparation.character x y*
    F (CubicPhaseMellin.shift zeta (-y)) y

/-- Absolute convergence of the sheared synthesis follows from the actual joint integral. -/
theorem integrable_synthesis {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {Ψ : Space → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ) {κ η : ℝ → ℂ}
    (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    (hη : ContDiff ℝ ∞ η) {a₀ a₁ : ℝ} (ha₀ : 0<a₀) (heta : Function.support η ⊆ Icc a₀ a₁)
    {c s T Δ b x : ℝ} (hc : 0<c) (hx : 0<x)
    (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (P σ u r₁ r₂ : ℝ) (a : Fin 3 → ℝ) (zeta : Fin 4 → ℂ) :
    Integrable (fun y : ℝ => ShortMellinSeparation.character x y*
      transform χ j l m Ψ κ η 1 P c σ s T Δ b u r₁ r₂ a (CubicPhaseMellin.shift zeta (-y)) y) := by
  have hi := AdmissibleShortTransverseConvergence.integrable_joint χ j l m
    hΨ hΨc hκ hκc hη ha₀ heta hc hs hΔ hDT hb P σ u r₁ r₂ x a zeta
  convert hi.integral_prod_right using 1
  funext y
  rw [transform,one_mul,CompactLogMellin.transform,←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [LogMellinRatioCharacter.weighted_character hx]
  ring

/-- Literal retained finite-y spectrum plus its actual exterior remainder. -/
theorem raw_eq_spectrum_add_tail {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {Ψ : Space → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ) {κ η : ℝ → ℂ}
    (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    (hη : ContDiff ℝ ∞ η) {a₀ a₁ : ℝ} (ha₀ : 0<a₀) (heta : Function.support η ⊆ Icc a₀ a₁)
    {c s T Δ b x : ℝ} (hc : 0<c) (hx : 0<x)
    (hclip : ∀v∈tsupport κ,c≤CoshResidualPhase.shape v)
    (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (P σ u r₁ r₂ : ℝ) (a : Fin 3 → ℝ) (L : Fin 4 → ℝ) {V : ℝ} (hV : V≠0)
    (Y : ℝ) (ρ : Fin 4 → ℝ) (t : Space) :
    let F := transform χ j l m Ψ κ η 1 P c σ s T Δ b u r₁ r₂ a
    MellinScaling.factor L (ProductMellin.verticalLine ρ t)*CompactLogMellin.transform
      (AdmissibleShortTransverseSeparation.raw χ j l m Ψ κ η P σ s T Δ b u r₁ r₂ x a)
      (ProductMellin.verticalLine ρ t)=
    AnisotropicShear.spectrum (AnisotropicHMellin.kernel q L
      (TransverseAnisotropicAmplitude.amplitude q L V x F) ρ) V Y t+
      MellinScaling.factor L (ProductMellin.verticalLine ρ t)*tail F x Y (ProductMellin.verticalLine ρ t) := by
  dsimp only
  rw [TransverseAnisotropicAmplitude.spectrum_eq q L hV]
  rw [AdmissibleShortTransverseSpectrum.transform_raw χ j l m hΨ hΨc hκ hκc hη ha₀ heta hc hx hclip hs hΔ hDT hb]
  rw [←mul_add]
  congr 1
  exact (integral_add_compl measurableSet_Icc
    (integrable_synthesis χ j l m hΨ hΨc hκ hκc hη ha₀ heta hc hx hs hΔ hDT hb
      P σ u r₁ r₂ a (ProductMellin.verticalLine ρ t))).symm

end DirichletWeylBound.AdmissibleShortTransverseTruncation
