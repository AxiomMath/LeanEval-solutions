module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaHalfCuspBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorRegularity
public import LeanEval.DirichletWeyl.WeylBoundDraft.ThetaPolynomialDomainPairing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaHalfComponentIntegrability
open UpperHalfPlane MeasureTheory TernaryThetaSelectedDilation TernaryThetaRectangularDiscriminant
open TernaryThetaPrincipalDomain TernaryThetaDomainPairing ThetaPolynomialDomainPairing
open TernaryThetaHalfCuspCoercivity

/-- Actual odd component at the internal rational half-source, independent of the original domain. -/
def oddKernel (M R : ℕ) (r : Residues M R) (z τ : ℍ) : ℂ :=
  TernaryThetaRectangularVectorKernel.normalized M R r (halfSource z) τ

def evenKernel (M R : ℕ) (r : Residues M R) (z τ : ℍ) : ℂ :=
  TernaryThetaRectangularEvenKernel.normalized M R r (halfSource z) τ

lemma continuous_oddKernel (M R : ℕ) [NeZero M] [NeZero R] (r : Residues M R) :
    Continuous (fun p : ℍ×ℍ=>oddKernel M R r p.1 p.2) :=
  (TernaryThetaRectangularVectorRegularity.continuous_normalized M R r).comp (f:=fun p : ℍ×ℍ=>(halfSource p.1,p.2))
    ((continuous_halfSource.comp continuous_fst).prodMk continuous_snd)

lemma continuous_evenKernel (M R : ℕ) [NeZero M] [NeZero R] (r : Residues M R) :
    Continuous (fun p : ℍ×ℍ=>evenKernel M R r p.1 p.2) :=
  (TernaryThetaRectangularEvenRegularity.continuous_normalized M R r).comp (f:=fun p : ℍ×ℍ=>(halfSource p.1,p.2))
    ((continuous_halfSource.comp continuous_fst).prodMk continuous_snd)

lemma odd_growth (M R : ℕ) [NeZero M] [NeZero R] (r : Residues M R) :
    Growth 6 (oddKernel M R r) := by
  intro σ δ hδ H
  exact TernaryThetaHalfCuspBounds.odd_normalized_bound M R r σ hδ H

lemma even_growth (M R : ℕ) [NeZero M] [NeZero R] (r : Residues M R) :
    Growth 6 (evenKernel M R r) := by
  intro σ δ hδ H
  exact TernaryThetaHalfCuspBounds.even_normalized_bound M R r σ hδ H

/-- Every odd half-source component is integrable over the unchanged original principal domain. -/
lemma integrable_odd (D M R : ℕ) [NeZero D] [NeZero M] [NeZero R]
    (F : ℍ→ℂ) (hF : Continuous F) (hd : AllCuspDecay F) (r : Residues M R) (τ : ℍ) :
    Integrable (fun z=>star (F z)*oddKernel M R r z τ) (volume.restrict (domain D)) :=
  ThetaPolynomialDomainPairing.integrable_pairing D F (oddKernel M R r) hF (continuous_oddKernel M R r) (odd_growth M R r) hd τ

/-- Every even half-source component is integrable over the same independent original domain. -/
lemma integrable_even (D M R : ℕ) [NeZero D] [NeZero M] [NeZero R]
    (F : ℍ→ℂ) (hF : Continuous F) (hd : AllCuspDecay F) (r : Residues M R) (τ : ℍ) :
    Integrable (fun z=>star (F z)*evenKernel M R r z τ) (volume.restrict (domain D)) :=
  ThetaPolynomialDomainPairing.integrable_pairing D F (evenKernel M R r) hF (continuous_evenKernel M R r) (even_growth M R r) hd τ

end DirichletWeylBound.TernaryThetaHalfComponentIntegrability
