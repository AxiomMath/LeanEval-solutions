module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransverseConvergence
public import LeanEval.DirichletWeyl.WeylBoundDraft.LogMellinRatioCharacter

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortTransverseSpectrum
open AdmissibleShortTransverseGeometry AdmissibleShortTransverseKernel AdmissibleShortTransverseTransform
open AdmissibleShortTransverseSeparation

/-- Exact full transverse spectrum of the true localized residual-phase Gaussian packet.
The proof establishes absolute Fubini from actual compact amplitudes and scalar Mellin decay. -/
theorem transform_raw {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {Ψ : Space → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ) {κ η : ℝ → ℂ}
    (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    (hη : ContDiff ℝ ∞ η) {a₀ a₁ : ℝ} (ha₀ : 0<a₀) (heta : Function.support η ⊆ Icc a₀ a₁)
    {c s T Δ b x : ℝ} (hc : 0<c) (hx : 0<x)
    (hclip : ∀v∈tsupport κ,c ≤ CoshResidualPhase.shape v)
    (hs : s^2=1) (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hb : |b| ≤ T)
    (P σ u r₁ r₂ : ℝ) (a : Fin 3 → ℝ) (zeta : Fin 4 → ℂ) :
    CompactLogMellin.transform (raw χ j l m Ψ κ η P σ s T Δ b u r₁ r₂ x a) zeta=
      ∫y : ℝ, ShortMellinSeparation.character x y*
        transform χ j l m Ψ κ η 1 P c σ s T Δ b u r₁ r₂ a (CubicPhaseMellin.shift zeta (-y)) y := by
  have hp (z : Space) :
      Complex.exp (-∑i,zeta i*(z i:ℂ))*raw χ j l m Ψ κ η P σ s T Δ b u r₁ r₂ x a z=
      ∫y : ℝ,ShortExponentialMultiplier.kernel η P y*
        (Complex.exp (-∑i,zeta i*(z i:ℂ))*ShortMellinSeparation.character
          (x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)) y*
          density χ j l m Ψ κ c σ s T Δ b u r₁ r₂ a y z) := by
    rw [raw_eq χ j l m Ψ hκ hκc hη ha₀ heta hc hx hclip hs hΔ hDT hb,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    ring
  unfold CompactLogMellin.transform
  simp_rw [hp]
  rw [integral_integral_swap (AdmissibleShortTransverseConvergence.integrable_joint χ j l m
    hΨ hΨc hκ hκc hη ha₀ heta hc hs hΔ hDT hb P σ u r₁ r₂ x a zeta)]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [transform,one_mul,CompactLogMellin.transform,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [LogMellinRatioCharacter.weighted_character hx]
  ring

end DirichletWeylBound.AdmissibleShortTransverseSpectrum
