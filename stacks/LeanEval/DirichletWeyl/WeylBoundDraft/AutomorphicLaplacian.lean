module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AutomorphicVariationalResolvent
public import LeanEval.DirichletWeyl.WeylBoundDraft.ResolventOperator

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AutomorphicLaplacian
open HyperbolicQuotient CompactQuotientL2 WeightedGradientL2
open AutomorphicClosedForm AutomorphicVariationalResolvent
open scoped Topology
variable {q : ℕ} [NeZero q] (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)

def baseResolvent : DomainL2 q →L[ℂ] DomainL2 q := resolvent ρ hρ 1 zero_lt_one

theorem base_injective : Function.Injective (baseResolvent ρ hρ) :=
  resolvent_injective ρ hρ 1 zero_lt_one

omit [NeZero q] in
theorem base_symmetric (f g : DomainL2 q) :
    inner ℂ (baseResolvent ρ hρ f) g = inner ℂ f (baseResolvent ρ hρ g) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (resolvent_selfAdjoint ρ hρ 1 zero_lt_one) f g

/-- The actual quotient Laplacian: domain range R₁, action A(R₁f)=f-R₁f. -/
def laplacian : DomainL2 q →ₗ.[ℂ] DomainL2 q :=
  ResolventOperator.operator (baseResolvent ρ hρ) (base_injective ρ hρ)

abbrev Domain := (laplacian ρ hρ).domain

def preimage : Domain ρ hρ →ₗ[ℂ] DomainL2 q :=
  (ResolventOperator.parametrization (baseResolvent ρ hρ) (base_injective ρ hρ)).symm.toLinearMap

def formLift : Domain ρ hρ →ₗ[ℂ] FormDomain ρ hρ :=
  (solution ρ hρ 1 zero_lt_one).toLinearMap.comp (preimage ρ hρ)

theorem inclusion_lift (u : Domain ρ hρ) : inclusion ρ hρ (formLift ρ hρ u) = u.val :=
  LinearEquiv.ofInjective_symm_apply (baseResolvent ρ hρ).toLinearMap u

theorem laplacian_apply (u : Domain ρ hρ) :
    laplacian ρ hρ u = preimage ρ hρ u - u.val := rfl

theorem dense_domain : Dense (Domain ρ hρ : Set (DomainL2 q)) :=
  ResolventOperator.dense_domain (baseResolvent ρ hρ) (base_injective ρ hρ) (base_symmetric ρ hρ)

theorem selfAdjoint : IsSelfAdjoint (laplacian ρ hρ) :=
  ResolventOperator.selfAdjoint (baseResolvent ρ hρ) (base_injective ρ hρ) (base_symmetric ρ hρ)

theorem isClosed : (laplacian ρ hρ).IsClosed := (selfAdjoint ρ hρ).isClosed

/-- The operator represents the genuine closed gradient form on its whole form domain. -/
theorem form_identity (u : Domain ρ hρ) (v : FormDomain ρ hρ) :
    closedEnergy ρ hρ (formLift ρ hρ u) v = inner ℂ (inclusion ρ hρ v) (laplacian ρ hρ u) := by
  have h := variational ρ hρ 1 zero_lt_one (preimage ρ hρ u) v
  change (1:ℂ) * inner ℂ (inclusion ρ hρ v) (inclusion ρ hρ (formLift ρ hρ u)) +
    closedEnergy ρ hρ (formLift ρ hρ u) v = inner ℂ (inclusion ρ hρ v) (preimage ρ hρ u) at h
  rw [one_mul, inclusion_lift] at h
  rw [laplacian_apply, inner_sub_right]
  exact eq_sub_of_add_eq' h

theorem quadratic (u : Domain ρ hρ) :
    inner ℂ u.val (laplacian ρ hρ u) = (‖closedGradient ρ hρ (formLift ρ hρ u)‖^2 : ℝ) := by
  have h := form_identity ρ hρ u (formLift ρ hρ u)
  rw [inclusion_lift, energy_self] at h
  exact h.symm

theorem nonnegative (u : Domain ρ hρ) :
    (inner ℂ u.val (laplacian ρ hρ u)).im = 0 ∧ 0 ≤ (inner ℂ u.val (laplacian ρ hρ u)).re := by
  rw [quadratic]
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
  exact sq_nonneg _

/-- A represented form vector belongs to the actual operator domain, with its represented value. -/
theorem of_form (u : FormDomain ρ hρ) (g : DomainL2 q)
    (hg : ∀ v : FormDomain ρ hρ, closedEnergy ρ hρ u v = inner ℂ (inclusion ρ hρ v) g) :
    ∃ hu : inclusion ρ hρ u ∈ Domain ρ hρ, laplacian ρ hρ ⟨inclusion ρ hρ u,hu⟩ = g := by
  have hs : solution ρ hρ 1 zero_lt_one (g + inclusion ρ hρ u) = u := by
    apply (existsUnique_solution ρ hρ 1 zero_lt_one (g + inclusion ρ hρ u)).unique
    · exact variational ρ hρ 1 zero_lt_one _
    · intro v
      rw [Complex.ofReal_one, one_mul, hg, inner_add_right, add_comm]
  have hr : baseResolvent ρ hρ (g + inclusion ρ hρ u) = inclusion ρ hρ u := by
    change inclusion ρ hρ (solution ρ hρ 1 zero_lt_one (g + inclusion ρ hρ u)) = _
    rw [hs]
  have hu : inclusion ρ hρ u ∈ Domain ρ hρ := ⟨g + inclusion ρ hρ u, hr⟩
  refine ⟨hu, ?_⟩
  exact (ResolventOperator.apply_of_resolvent_eq (baseResolvent ρ hρ)
    (base_injective ρ hρ) hr hu).trans (add_sub_cancel_right g _)

end DirichletWeylBound.AutomorphicLaplacian
