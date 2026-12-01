module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AutomorphicLaplacian

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AutomorphicLaplacianResolvent
open HyperbolicQuotient CompactQuotientL2 WeightedGradientL2
open AutomorphicClosedForm AutomorphicVariationalResolvent AutomorphicLaplacian
variable {q : ℕ} [NeZero q] (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)
variable (lam : ℝ) (hlam : 0 < lam)

/-- Every positive-parameter variational resolvent takes values in the actual operator domain. -/
theorem resolvent_domain (f : DomainL2 q) :
    ∃ hu : resolvent ρ hρ lam hlam f ∈ Domain ρ hρ,
      laplacian ρ hρ ⟨resolvent ρ hρ lam hlam f,hu⟩ =
        f - (lam:ℂ) • resolvent ρ hρ lam hlam f := by
  apply of_form ρ hρ (solution ρ hρ lam hlam f) (f - (lam:ℂ) • resolvent ρ hρ lam hlam f)
  intro v
  rw [inner_sub_right, inner_smul_right]
  exact eq_sub_of_add_eq' (variational ρ hρ lam hlam f v)

def resolventLift (f : DomainL2 q) : Domain ρ hρ :=
  ⟨resolvent ρ hρ lam hlam f, (resolvent_domain ρ hρ lam hlam f).choose⟩

theorem resolvent_right_inverse (f : DomainL2 q) :
    laplacian ρ hρ (resolventLift ρ hρ lam hlam f) +
      (lam:ℂ) • (resolventLift ρ hρ lam hlam f).val = f := by
  rw [show laplacian ρ hρ (resolventLift ρ hρ lam hlam f) =
    f - (lam:ℂ) • resolvent ρ hρ lam hlam f from
      (resolvent_domain ρ hρ lam hlam f).choose_spec]
  exact sub_add_cancel _ _

theorem solution_of_operator (u : Domain ρ hρ) :
    solution ρ hρ lam hlam (laplacian ρ hρ u + (lam:ℂ) • u.val) = formLift ρ hρ u := by
  apply (existsUnique_solution ρ hρ lam hlam _).unique
  · exact variational ρ hρ lam hlam _
  · intro v
    rw [inclusion_lift, form_identity, inner_add_right, inner_smul_right, add_comm]

theorem resolvent_left_inverse (u : Domain ρ hρ) :
    resolvent ρ hρ lam hlam (laplacian ρ hρ u + (lam:ℂ) • u.val) = u.val := by
  rw [← inclusion_solution, solution_of_operator, inclusion_lift]

/-- Both inverse identities on the genuine operator domain, for every positive parameter. -/
theorem inverse :
    (∀ f : DomainL2 q, laplacian ρ hρ (resolventLift ρ hρ lam hlam f) +
      (lam:ℂ) • (resolventLift ρ hρ lam hlam f).val = f) ∧
    (∀ u : Domain ρ hρ, resolvent ρ hρ lam hlam
      (laplacian ρ hρ u + (lam:ℂ) • u.val) = u.val) :=
  ⟨resolvent_right_inverse ρ hρ lam hlam, resolvent_left_inverse ρ hρ lam hlam⟩

include hlam in
/-- The shifted unbounded operator is bijective from its actual domain onto quotient L². -/
theorem shifted_bijective :
    Function.Bijective (fun u : Domain ρ hρ => laplacian ρ hρ u + (lam:ℂ) • u.val) := by
  constructor
  · intro u v h
    apply Subtype.ext
    rw [← resolvent_left_inverse ρ hρ lam hlam u, ← resolvent_left_inverse ρ hρ lam hlam v]
    exact congrArg (resolvent ρ hρ lam hlam) h
  · intro f
    exact ⟨resolventLift ρ hρ lam hlam f, resolvent_right_inverse ρ hρ lam hlam f⟩

end DirichletWeylBound.AutomorphicLaplacianResolvent
