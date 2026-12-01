module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AutomorphicLaplacian

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalFormIntertwining
open HyperbolicQuotient CompactQuotientL2 WeightedGradientL2 WeightedTestForm
open AutomorphicClosedForm AutomorphicDirichletForm AutomorphicVariationalResolvent
variable {q : ℕ} (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)

/-- Symmetry on the actual test graph extends to the full original closed form. -/
theorem energy_of_core (U : FormDomain ρ hρ →L[ℂ] FormDomain ρ hρ)
    (V : testDomain ρ hρ →ₗ[ℂ] testDomain ρ hρ)
    (hU : ∀ x, U (testInclusion ρ hρ x) = testInclusion ρ hρ (V x))
    (hV : ∀ x y, form ρ hρ (V x) y = form ρ hρ x (V y))
    (u v : FormDomain ρ hρ) : closedEnergy ρ hρ (U u) v = closedEnergy ρ hρ u (U v) := by
  have hc (x : testDomain ρ hρ) :
      (fun v => closedEnergy ρ hρ (U (testInclusion ρ hρ x)) v) =
      (fun v => closedEnergy ρ hρ (testInclusion ρ hρ x) (U v)) := by
    apply (tests_dense_graphNorm ρ hρ).equalizer
    · unfold closedEnergy; fun_prop
    · unfold closedEnergy; fun_prop
    · funext y
      dsimp only [Function.comp_apply]
      rw [hU, hU, energy_test, energy_test]
      exact hV x y
  have he : (fun u => closedEnergy ρ hρ (U u) v) =
      (fun u => closedEnergy ρ hρ u (U v)) := by
    apply (tests_dense_graphNorm ρ hρ).equalizer
    · unfold closedEnergy; fun_prop
    · unfold closedEnergy; fun_prop
    · funext x
      exact congrFun (hc x) v
  exact congrFun he u

variable (T : DomainL2 q →L[ℂ] DomainL2 q)
  (U : FormDomain ρ hρ →L[ℂ] FormDomain ρ hρ)
  (hi : ∀ u, inclusion ρ hρ (U u) = T (inclusion ρ hρ u))
  (hT : T.toLinearMap.IsSymmetric)
  (he : ∀ u v, closedEnergy ρ hρ (U u) v = closedEnergy ρ hρ u (U v))

include hi hT he

/-- Variational uniqueness for the original full form gives exact positive-resolvent covariance. -/
theorem solution_commute (lam : ℝ) (hlam : 0 < lam) (f : DomainL2 q) :
    U (solution ρ hρ lam hlam f) = solution ρ hρ lam hlam (T f) := by
  have hs : ∀ x y : DomainL2 q, inner ℂ (T x) y = inner ℂ x (T y) := hT
  apply (existsUnique_solution ρ hρ lam hlam (T f)).unique
  · intro v
    have h := variational ρ hρ lam hlam f (U v)
    rw [hi] at h
    rw [hi, he, ← hs, ← hs]
    exact h
  · exact variational ρ hρ lam hlam (T f)

/-- This is commutation with the original resolvent, for every positive parameter. -/
theorem resolvent_commute (lam : ℝ) (hlam : 0 < lam) (f : DomainL2 q) :
    T (resolvent ρ hρ lam hlam f) = resolvent ρ hρ lam hlam (T f) := by
  rw [← inclusion_solution, ← hi, solution_commute ρ hρ T U hi hT he]
  rfl

variable [NeZero q]

/-- True original unbounded-domain preservation and equality of the original Laplacian actions. -/
theorem laplacian_preserves (f : AutomorphicLaplacian.Domain ρ hρ) :
    ∃ hf : T f.val ∈ AutomorphicLaplacian.Domain ρ hρ,
      AutomorphicLaplacian.laplacian ρ hρ ⟨T f.val,hf⟩ =
        T (AutomorphicLaplacian.laplacian ρ hρ f) := by
  have hs : ∀ x y : DomainL2 q, inner ℂ (T x) y = inner ℂ x (T y) := hT
  have h := AutomorphicLaplacian.of_form ρ hρ (U (AutomorphicLaplacian.formLift ρ hρ f))
    (T (AutomorphicLaplacian.laplacian ρ hρ f)) (by
      intro v
      rw [he, AutomorphicLaplacian.form_identity, hi, hs])
  simpa only [hi, AutomorphicLaplacian.inclusion_lift] using h

end DirichletWeylBound.OriginalFormIntertwining
