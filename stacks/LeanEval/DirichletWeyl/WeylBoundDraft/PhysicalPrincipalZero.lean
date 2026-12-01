module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalPrincipalAmplitude
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalShift
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalSpectrumRestriction
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalProfile

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PhysicalPrincipalZero
open Complex Real Set MeasureTheory ProductMellin AnisotropicHMellin

lemma amplitude (q : ℕ)(L : Fin 4→ℝ)(r : ℝ) : PhysicalPrincipalAmplitude.amplitude q L r 0=0 := by
  funext s y
  simp [PhysicalPrincipalAmplitude.amplitude,TransverseAnisotropicAmplitude.amplitude]

lemma principal {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(L ρ : Fin 4→ℝ)(V Y : ℝ) :
    AnisotropicPrincipal.principal χ L 0 ρ V Y=0 := by
  simp [AnisotropicPrincipal.principal,kernel]

lemma remainder {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(L : Fin 4→ℝ)(a b Z V Y : ℝ) :
    AnisotropicPrincipalShift.remainder χ L 0 a b Z V Y=0 := by
  simp [AnisotropicPrincipalShift.remainder,AnisotropicPrincipalShift.contourError,
    AnisotropicPrincipalCoordinate.error,AnisotropicPrincipalRectangle.coordinate,
    VerticalContour.horizontalIntegral,VerticalContour.verticalIntegral,AnisotropicContourTails.tail,
    AnisotropicPrincipalCoordinate.integrand,kernel]

lemma tail {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(L ρ : Fin 4→ℝ)(r : ℝ)(S : Set ℝ) :
    AnisotropicPrincipalProfile.error χ (PhysicalSpectrumRestriction.spectrum L 0 ρ r S) ρ=0 := by
  simp [AnisotropicPrincipalProfile.error,PhysicalSpectrumRestriction.spectrum]

end DirichletWeylBound.PhysicalPrincipalZero
