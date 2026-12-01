module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.GraphBase0
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothProjectiveVariety
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus
public import StacksFrontier.AlgebraicGeometry.AmpleImmersionReduction.Generation
public import StacksFrontier.AlgebraicGeometry.NonvanishingPullback.GlobalSections

set_option maxSynthPendingDepth 3

/-!
# Helpers for `KLOSDraft.Picard.Ji.Graph`

Proofs of the two helper statements of `Graph.lean`, with identical statements.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Ji

variable {X : Scheme.{u}} {k : Type u} [Field k]
  {L : X.Modules} [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  {m : ℕ} (σ : Fin (m + 1) → Γ(L, ⊤))

/-- On `U = X ∖ B` the sections `σᵢ|_U` generate. -/
theorem generatesStalks_baseFreeOpen [Stacks.Ample.IsInvertibleModule X L] :
    Stacks.ProjectiveFromSections.GeneratesStalks (L := (Scheme.Modules.pullback (baseFreeOpen σ).ι).obj L)
      (fun i => AlgebraicGeometry.pullbackGlobalSections (baseFreeOpen σ).ι L (σ i)) := by
  haveI := Stacks.InvertiblePullback.isInvertibleModule_pullback (baseFreeOpen σ).ι L
  refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem _ fun x => ?_
  have hx : (baseFreeOpen σ).ι x ∉ baseLocus σ := x.2
  simp only [baseLocus, Set.mem_setOf_eq, not_forall] at hx
  obtain ⟨i, hi⟩ := hx
  refine ⟨i, ?_⟩
  rw [Stacks.NonvanishingOpen.mem_nonvanishingOpen]
  rw [← Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections]
  show (baseFreeOpen σ).ι x ∈ Stacks.Ample.nonvanishingLocus L (σ i)
  rw [AlgebraicGeometry.mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme]
  exact hi

/-- `ℙᵐ_k` is integral. -/
instance isIntegral_projectiveSpaceOver_field (m : ℕ) :
    IsIntegral (projectiveSpaceOver m (Spec (.of k))) :=
  projectiveSpaceOverRing.isIntegral k m

end KLOS.Ji

end
