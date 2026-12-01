module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhPrincipalResidue
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellPrincipalTruncation
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhHZero
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalPrincipalZero
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellPhaseScale

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhPrincipalTerms
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson DyadicRescale
open AdmissibleShortHGaussianNormalized AdmissibleShortSinhHChart

/-- Literal original coefficient, with U_phase=x/r² and unchanged nearzero radius R. -/
def coefficient {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ R r K : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs)(k : PhysicalProfileDyadic.Index 4)(σ b : ℝ) : AnisotropicHMellin.Amplitude :=
  SinhShellCoefficientMass.coefficient BroadUniformLogProfile.family (AdmissibleShortHFullFamily.cutoffs q T M,k)
    (PositiveIntervalCutoff.cutoff (1/K) K) χ 0 0 0 σ (-1) T Δ b (firstScale q v.2)
    (secondScale q ((v.1+1:ℕ):ℝ) v.2) (Real.log (center q v.2 (PhysicalProfileDyadic.scales k)*r)) r R
    (phaseScale q v.2 e (PhysicalProfileDyadic.scales k) σ/r^2)
    (shellParameters σ v.2 e (PhysicalProfileDyadic.scales k) r)

/-- Phase-adapted coefficient with true character r², V=1 and original normalization. -/
def amplitude {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ R r K : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs)(k : PhysicalProfileDyadic.Index 4)(σ b : ℝ) : AnisotropicHMellin.Amplitude :=
  PhysicalPrincipalAmplitude.amplitude q (PhysicalProfileDyadic.scales k) (r^2)
    (coefficient χ T Δ R r K M v e k σ b)

def full {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ R r : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs)(k : PhysicalProfileDyadic.Index 4)(σ b : ℝ)(ρ : Fin 4→ℝ) : ProductMellin.Space 4→ℂ :=
  SinhShellPhysicalSpectrum.spectrum BroadUniformLogProfile.family (AdmissibleShortHFullFamily.cutoffs q T M,k)
    (PhysicalProfileDyadic.scales k) ρ χ 0 0 0 σ (-1) T Δ b (firstScale q v.2)
    (secondScale q ((v.1+1:ℕ):ℝ) v.2) (Real.log (center q v.2 (PhysicalProfileDyadic.scales k)*r))
    r R (phaseScale q v.2 e (PhysicalProfileDyadic.scales k) σ)
    (shellParameters σ v.2 e (PhysicalProfileDyadic.scales k) r)

def left {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ R r K : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs)(k : PhysicalProfileDyadic.Index 4)(σ b c Y : ℝ) : ℂ :=
  AnisotropicPrincipal.principal χ (PhysicalProfileDyadic.scales k) (amplitude χ T Δ R r K M v e k σ b) (fun _=>1-c) 1 Y

def contour {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ R r K : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs)(k : PhysicalProfileDyadic.Index 4)(σ b c Z Y : ℝ) : ℂ :=
  AnisotropicPrincipalShift.remainder χ (PhysicalProfileDyadic.scales k) (amplitude χ T Δ R r K M v e k σ b) (1-c) (1+c) Z 1 Y

def tail {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ R r K : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs)(k : PhysicalProfileDyadic.Index 4)(σ b c Y : ℝ) : ℂ :=
  AnisotropicPrincipalProfile.error χ (PhysicalSpectrumRestriction.spectrum (PhysicalProfileDyadic.scales k)
    (coefficient χ T Δ R r K M v e k σ b) (fun _=>1+c) (r^2) (Icc (-Y) Y)ᶜ) (fun _=>1+c)

end DirichletWeylBound.AdmissibleShortSinhPrincipalTerms
