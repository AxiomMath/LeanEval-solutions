module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierPhysicalCorePhase
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransverseTruncation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CarrierPhysicalCoreSpectrum
open Complex Real Set MeasureTheory
open AdmissibleShortTransverseGeometry CarrierCoreScalarCutoff
open scoped ContDiff

/-- The exact full Mellin spectrum of the actual physical core, with fixed positive scalar eta.
The Gaussian center is unchanged; only the residual scalar coefficient is normalized by U. -/
theorem original_eq {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    {Ψ : Space→ℂ}(hΨ : ContDiff ℝ ∞ Ψ)(hΨc : HasCompactSupport Ψ)
    {ψ : ℝ→ℂ}(hψ : ContDiff ℝ ∞ ψ){d D δ lo hi T Δ b x : ℝ}
    (hd : 0<d)(hdD : d≤D)(hδ : δ≤1)(hs : Function.support ψ⊆Icc (-δ) δ)
    (hlo : 0<lo)(hhi : 0<hi)(hT : 0<T)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)(hx : 0<x)
    (σ u r₁ r₂ : ℝ)(a : Fin 3→ℝ)
    (hpar : ∀z∈Function.support Ψ,lo*Real.exp u≤x*CubicPhaseMellin.ratio (ProductMellin.expPoint z) ∧
      x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)≤hi*Real.exp u)(ξ : Fin 4→ℂ) :
    CompactLogMellin.transform (CarrierTransverseRemainder.original χ j l m Ψ (physical ψ d D (T/Real.exp u))
      σ T Δ b u r₁ r₂ x a) ξ=
      ∫y : ℝ,ShortMellinSeparation.character (x/(T^2/Real.exp u)) y*
        AdmissibleShortTransverseTransform.transform χ j l m Ψ (physical ψ d D (T/Real.exp u))
          (ResidualScalarCutoff.cutoff d (2*D) lo hi) 1 (2*Real.pi*σ*(T^2/Real.exp u))
          ((d*(T/Real.exp u))^2/Real.cosh 1^2) σ (-1) T Δ b u r₁ r₂ a (CubicPhaseMellin.shift ξ (-y)) y := by
  have hψc : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  have hD : 0<D := hd.trans_le hdD
  rw [CarrierPhysicalCorePhase.original_eq χ j l m Ψ hd hdD hδ hs hlo hT σ Δ b u r₁ r₂ x a hpar]
  exact AdmissibleShortTransverseSpectrum.transform_raw χ j l m hΨ hΨc (smooth hψ d D _) hψc.mul_right
    (ResidualScalarCutoff.contDiff d (2*D) lo hi)
    (by exact div_pos (ResidualScalarCutoff.lower_pos hd hlo) (by norm_num))
    (PositiveIntervalCutoff.support (ResidualScalarCutoff.lower_pos hd hlo)
      (ResidualScalarCutoff.upper_pos (by positivity) hhi)) (by positivity) (by positivity)
    (fun v hv=>clip hd hdD (by positivity) hδ hs hv) (by norm_num) hΔ hDT hb _ _ _ _ _ _ ξ

/-- Genuine absolute convergence of that sheared full-y spectrum. -/
theorem integrable_synthesis {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    {Ψ : Space→ℂ}(hΨ : ContDiff ℝ ∞ Ψ)(hΨc : HasCompactSupport Ψ)
    {ψ : ℝ→ℂ}(hψ : ContDiff ℝ ∞ ψ){d D δ lo hi T Δ b x : ℝ}
    (hd : 0<d)(hdD : d≤D)(hs : Function.support ψ⊆Icc (-δ) δ)
    (hlo : 0<lo)(hhi : 0<hi)(hT : 0<T)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)(hx : 0<x)
    (σ u r₁ r₂ : ℝ)(a : Fin 3→ℝ)(ξ : Fin 4→ℂ) :
    Integrable (fun y : ℝ=>ShortMellinSeparation.character (x/(T^2/Real.exp u)) y*
      AdmissibleShortTransverseTransform.transform χ j l m Ψ (physical ψ d D (T/Real.exp u))
        (ResidualScalarCutoff.cutoff d (2*D) lo hi) 1 (2*Real.pi*σ*(T^2/Real.exp u))
        ((d*(T/Real.exp u))^2/Real.cosh 1^2) σ (-1) T Δ b u r₁ r₂ a (CubicPhaseMellin.shift ξ (-y)) y) := by
  have hψc : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  have hD : 0<D := hd.trans_le hdD
  exact AdmissibleShortTransverseTruncation.integrable_synthesis χ j l m hΨ hΨc (smooth hψ d D _) hψc.mul_right
    (ResidualScalarCutoff.contDiff d (2*D) lo hi)
    (by exact div_pos (ResidualScalarCutoff.lower_pos hd hlo) (by norm_num))
    (PositiveIntervalCutoff.support (ResidualScalarCutoff.lower_pos hd hlo)
      (ResidualScalarCutoff.upper_pos (by positivity) hhi)) (by positivity) (by positivity)
    (by norm_num) hΔ hDT hb _ _ _ _ _ _ ξ

/-- The exact complex original scalar amplitude remains inside the genuine F transform. -/
theorem original_amp {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    {Ψ : Space→ℂ}(hΨ : ContDiff ℝ ∞ Ψ)(hΨc : HasCompactSupport Ψ)
    {ψ : ℝ→ℂ}(hψ : ContDiff ℝ ∞ ψ){d D δ lo hi T Δ b x : ℝ}
    (hd : 0<d)(hdD : d≤D)(hδ : δ≤1)(hs : Function.support ψ⊆Icc (-δ) δ)
    (hlo : 0<lo)(hhi : 0<hi)(hT : 0<T)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)(hx : 0<x)
    (σ u r₁ r₂ : ℝ)(a : Fin 3→ℝ)
    (hpar : ∀z∈Function.support Ψ,lo*Real.exp u≤x*CubicPhaseMellin.ratio (ProductMellin.expPoint z) ∧
      x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)≤hi*Real.exp u)(A : ℂ)(ξ : Fin 4→ℂ) :
    A*CompactLogMellin.transform (CarrierTransverseRemainder.original χ j l m Ψ (physical ψ d D (T/Real.exp u))
      σ T Δ b u r₁ r₂ x a) ξ=
      ∫y : ℝ,ShortMellinSeparation.character (x/(T^2/Real.exp u)) y*
        AdmissibleShortTransverseTransform.transform χ j l m Ψ (physical ψ d D (T/Real.exp u))
          (ResidualScalarCutoff.cutoff d (2*D) lo hi) A (2*Real.pi*σ*(T^2/Real.exp u))
          ((d*(T/Real.exp u))^2/Real.cosh 1^2) σ (-1) T Δ b u r₁ r₂ a (CubicPhaseMellin.shift ξ (-y)) y := by
  rw [original_eq χ j l m hΨ hΨc hψ hd hdD hδ hs hlo hhi hT hΔ hDT hb hx σ u r₁ r₂ a hpar,
    ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  unfold AdmissibleShortTransverseTransform.transform
  ring

/-- Absolute convergence also retains an arbitrary complex amplitude inside F. -/
theorem integrable_amp {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    {Ψ : Space→ℂ}(hΨ : ContDiff ℝ ∞ Ψ)(hΨc : HasCompactSupport Ψ)
    {ψ : ℝ→ℂ}(hψ : ContDiff ℝ ∞ ψ){d D δ lo hi T Δ b x : ℝ}
    (hd : 0<d)(hdD : d≤D)(hs : Function.support ψ⊆Icc (-δ) δ)
    (hlo : 0<lo)(hhi : 0<hi)(hT : 0<T)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)(hx : 0<x)
    (σ u r₁ r₂ : ℝ)(a : Fin 3→ℝ)(A : ℂ)(ξ : Fin 4→ℂ) :
    Integrable (fun y : ℝ=>ShortMellinSeparation.character (x/(T^2/Real.exp u)) y*
      AdmissibleShortTransverseTransform.transform χ j l m Ψ (physical ψ d D (T/Real.exp u))
        (ResidualScalarCutoff.cutoff d (2*D) lo hi) A (2*Real.pi*σ*(T^2/Real.exp u))
        ((d*(T/Real.exp u))^2/Real.cosh 1^2) σ (-1) T Δ b u r₁ r₂ a (CubicPhaseMellin.shift ξ (-y)) y) := by
  have h := (integrable_synthesis χ j l m hΨ hΨc hψ hd hdD hs hlo hhi hT hΔ hDT hb hx σ u r₁ r₂ a ξ).const_mul A
  convert h using 1
  funext y
  unfold AdmissibleShortTransverseTransform.transform
  ring

end DirichletWeylBound.CarrierPhysicalCoreSpectrum
