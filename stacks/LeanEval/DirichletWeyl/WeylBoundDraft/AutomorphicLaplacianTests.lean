module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AutomorphicLaplacian
public import LeanEval.DirichletWeyl.WeylBoundDraft.ClosedFormTestGreen

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AutomorphicLaplacianTests
open HyperbolicQuotient CompactQuotientL2 WeightedGradientL2
open AutomorphicClosedForm AutomorphicLaplacian AutomorphicDirichletForm ClosedFormTestGreen
open MeasureTheory
variable {q : ℕ} [NeZero q] (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)

/-- Actual compact smooth weighted Poincaré tests belong to the operator domain. -/
theorem test_domain (φ : SmoothSeed) :
    ∃ hu : value ρ hρ φ ∈ Domain ρ hρ,
      laplacian ρ hρ ⟨value ρ hρ φ,hu⟩ = lapValue ρ hρ φ :=
  of_form ρ hρ (testInclusion ρ hρ (ofSeed ρ hρ φ)) (lapValue ρ hρ φ) (closed_green ρ hρ φ)

def testVector (φ : SmoothSeed) : Domain ρ hρ :=
  ⟨value ρ hρ φ,(test_domain ρ hρ φ).choose⟩

theorem test_apply (φ : SmoothSeed) :
    laplacian ρ hρ (testVector ρ hρ φ) = lapValue ρ hρ φ := (test_domain ρ hρ φ).choose_spec

/-- Equality in actual quotient L² to the literal negative hyperbolic differential expression. -/
theorem test_apply_ae (φ : SmoothSeed) :
    (laplacian ρ hρ (testVector ρ hρ φ) : UpperHalfPlane → ℂ) =ᵐ[volume.restrict (gamma0Domain q)]
      differential ρ φ := by
  rw [test_apply]
  exact lapValue_ae ρ hρ φ

end DirichletWeylBound.AutomorphicLaplacianTests
