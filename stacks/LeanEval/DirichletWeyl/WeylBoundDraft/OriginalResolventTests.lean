module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AutomorphicVariationalResolvent
public import LeanEval.DirichletWeyl.WeylBoundDraft.ClosedFormTestGreen

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalResolventTests
open HyperbolicQuotient CompactQuotientL2 WeightedGradientL2
open AutomorphicClosedForm AutomorphicDirichletForm AutomorphicVariationalResolvent
open ClosedFormTestGreen
open scoped ComplexConjugate
variable {q : ℕ} (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)

/-- Green's identity in the solution slot holds on the entire ORIGINAL closed form domain. -/
theorem green_test_right (u : FormDomain ρ hρ) (φ : SmoothSeed) :
    closedEnergy ρ hρ u (testInclusion ρ hρ (ofSeed ρ hρ φ)) =
      inner ℂ (lapValue ρ hρ φ) (inclusion ρ hρ u) := by
  calc
    _ = conj (closedEnergy ρ hρ (testInclusion ρ hρ (ofSeed ρ hρ φ)) u) :=
      energy_hermitian ρ hρ u _
    _ = conj (inner ℂ (inclusion ρ hρ u) (lapValue ρ hρ φ)) :=
      congrArg conj (closed_green ρ hρ φ u)
    _ = _ := inner_conj_symm _ _

/-- Exact shifted test identity for the ORIGINAL full variational resolvent. -/
theorem shifted_test (lam : ℝ) (hlam : 0 < lam) (f : DomainL2 q) (φ : SmoothSeed) :
    inner ℂ ((lam : ℂ) • value ρ hρ φ + lapValue ρ hρ φ)
      (resolvent ρ hρ lam hlam f) = inner ℂ (value ρ hρ φ) f := by
  have h := variational ρ hρ lam hlam f (testInclusion ρ hρ (ofSeed ρ hρ φ))
  rw [green_test_right] at h
  change (lam : ℂ) * inner ℂ (value ρ hρ φ) (resolvent ρ hρ lam hlam f) +
    inner ℂ (lapValue ρ hρ φ) (resolvent ρ hρ lam hlam f) =
      inner ℂ (value ρ hρ φ) f at h
  simpa only [inner_add_left, inner_smul_left, Complex.conj_ofReal] using h

/-- The same identity in the first-slot-linear integral convention. -/
theorem shifted_test_conj (lam : ℝ) (hlam : 0 < lam) (f : DomainL2 q) (φ : SmoothSeed) :
    (lam : ℂ) * inner ℂ (resolvent ρ hρ lam hlam f) (value ρ hρ φ) +
      inner ℂ (resolvent ρ hρ lam hlam f) (lapValue ρ hρ φ) =
        inner ℂ f (value ρ hρ φ) := by
  have h := congrArg conj (shifted_test ρ hρ lam hlam f φ)
  simpa only [inner_conj_symm, inner_add_right, inner_smul_right] using h

/-- Actual smooth tests are recovered by the full resolvent of their shifted differential value. -/
theorem shifted_test_inverse (lam : ℝ) (hlam : 0 < lam) (φ : SmoothSeed) :
    resolvent ρ hρ lam hlam ((lam : ℂ) • value ρ hρ φ + lapValue ρ hρ φ) =
      value ρ hρ φ := by
  have hs : solution ρ hρ lam hlam ((lam : ℂ) • value ρ hρ φ + lapValue ρ hρ φ) =
      testInclusion ρ hρ (ofSeed ρ hρ φ) := by
    apply (existsUnique_solution ρ hρ lam hlam _).unique
    · exact variational ρ hρ lam hlam _
    · intro v
      rw [closed_green]
      change (lam : ℂ) * inner ℂ (inclusion ρ hρ v) (value ρ hρ φ) +
        inner ℂ (inclusion ρ hρ v) (lapValue ρ hρ φ) = _
      rw [inner_add_right, inner_smul_right]
  rw [← inclusion_solution, hs]
  rfl

end DirichletWeylBound.OriginalResolventTests
