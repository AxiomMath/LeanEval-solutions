module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AutomorphicClosedForm
public import LeanEval.DirichletWeyl.WeylBoundDraft.ScaledGraphResolvent
public import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AutomorphicVariationalResolvent
open HyperbolicQuotient CompactQuotientL2 WeightedGradientL2
open AutomorphicClosedForm
open scoped Topology
variable {q : ℕ} (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)
variable (lam : ℝ) (hlam : 0 < lam)

/-- Positive variational solution in the actual closed quotient form domain. -/
def solution : DomainL2 q →L[ℂ] FormDomain ρ hρ :=
  ScaledGraphProjection.solution (closedGraph ρ hρ) (Real.sqrt lam) (Real.sqrt_pos.mpr hlam).ne'

/-- Bounded complex-linear resolvent on the genuine hyperbolic quotient Hilbert space. -/
def resolvent : DomainL2 q →L[ℂ] DomainL2 q :=
  ScaledGraphProjection.resolvent (closedGraph ρ hρ) (Real.sqrt lam) (Real.sqrt_pos.mpr hlam).ne'

@[simp] theorem inclusion_solution (f : DomainL2 q) :
    inclusion ρ hρ (solution ρ hρ lam hlam f) = resolvent ρ hρ lam hlam f := rfl

/-- Exact variational equation with conjugate-linear test slot and linear solution slot. -/
theorem variational (f : DomainL2 q) (v : FormDomain ρ hρ) :
    (lam : ℂ) * inner ℂ (inclusion ρ hρ v) (inclusion ρ hρ (solution ρ hρ lam hlam f)) +
      closedEnergy ρ hρ (solution ρ hρ lam hlam f) v = inner ℂ (inclusion ρ hρ v) f := by
  have h := ScaledGraphProjection.variational (closedGraph ρ hρ) (Real.sqrt lam)
    (Real.sqrt_pos.mpr hlam).ne' f v
  rw [← Complex.ofReal_pow, Real.sq_sqrt hlam.le] at h
  exact h

include hlam in
theorem existsUnique_solution (f : DomainL2 q) :
    ∃! u : FormDomain ρ hρ, ∀ v : FormDomain ρ hρ,
      (lam : ℂ) * inner ℂ (inclusion ρ hρ v) (inclusion ρ hρ u) +
        closedEnergy ρ hρ u v = inner ℂ (inclusion ρ hρ v) f := by
  refine ⟨solution ρ hρ lam hlam f, variational ρ hρ lam hlam f, ?_⟩
  intro u hu
  apply ScaledGraphResolvent.solution_unique (closedGraph ρ hρ) (Real.sqrt lam)
    (Real.sqrt_pos.mpr hlam).ne' f u
  intro v
  rw [← Complex.ofReal_pow, Real.sq_sqrt hlam.le]
  exact hu v

/-- The sharp coercive operator-norm bound. -/
theorem norm_resolvent_le : ‖resolvent ρ hρ lam hlam‖ ≤ 1 / lam := by
  have h := ScaledGraphResolvent.norm_le (closedGraph ρ hρ) (Real.sqrt lam)
    (Real.sqrt_pos.mpr hlam).ne'
  simpa only [resolvent, Real.sq_sqrt hlam.le, one_div] using h

theorem resolvent_selfAdjoint : IsSelfAdjoint (resolvent ρ hρ lam hlam) :=
  ScaledGraphResolvent.selfAdjoint (closedGraph ρ hρ) (Real.sqrt lam) (Real.sqrt_pos.mpr hlam).ne'

theorem resolvent_positive : (resolvent ρ hρ lam hlam).IsPositive :=
  ScaledGraphResolvent.positive (closedGraph ρ hρ) (Real.sqrt lam) (Real.sqrt_pos.mpr hlam).ne'

theorem resolvent_injective [NeZero q] : Function.Injective (resolvent ρ hρ lam hlam) :=
  ScaledGraphResolvent.injective (closedGraph ρ hρ) (Real.sqrt lam) (Real.sqrt_pos.mpr hlam).ne'
    (inclusion_denseRange ρ hρ)

end DirichletWeylBound.AutomorphicVariationalResolvent
