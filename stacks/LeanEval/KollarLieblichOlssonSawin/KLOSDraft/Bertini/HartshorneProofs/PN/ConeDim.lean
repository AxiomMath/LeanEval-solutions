module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.ConeDimAux

set_option maxSynthPendingDepth 3

/-!
# Dimension of the completed cone

For a proper homogeneous ideal `J` of `S = K[X₀,…,X_N]`, the completed cone `B_J = Ŝ / JŜ` has the
same Krull dimension as `S / J`.  The proof reduces (via completion and localisation at `irr`) to
the height computation of `ConeDimAux`.

## Main results
* `KLOS.Bertini.Hartshorne.PN.coneRing_dim` : `dim B_J = dim S/J`.
-/

@[expose] public noncomputable section

open Order TopologicalSpace IsLocalRing

universe u

namespace KLOS.Bertini.Hartshorne.PN

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K] {N : ℕ}

/-- **Dimension of the completed cone** : `dim B_J = dim S/J` for a homogeneous ideal
`J ≤ irr`. (Completion: Stacks `AdicCompletionDimension`; localization: `S/J` is a f.g.
`K`-algebra, `irr/J` is a maximal ideal and each minimal prime `q ≤ irr` of `J` is a homogeneous
prime with `ht(irr/q) = dim S/q` by the dimension formula for f.g. domains over a field.) -/
theorem coneRing_dim (J : Ideal (S K N)) (hJ : J.IsHomogeneous (grading K N)) (hJ1 : J ≠ ⊤) :
    ringKrullDim (coneRing K N J) = ringKrullDim (S K N ⧸ J) := by
  letI := coneQuot_isLocalRing J hJ hJ1
  have hle : J ≤ irr K N :=
    Stacks.ProjectiveSpace.le_irrelevant_of_isHomogeneous_of_ne_top hJ hJ1
  have key : ∀ I : Ideal (Sloc K N ⧸ coneIdeal J), I = maximalIdeal (Sloc K N ⧸ coneIdeal J) →
      ringKrullDim (AdicCompletion I (Sloc K N ⧸ coneIdeal J)) =
        ringKrullDim (Sloc K N ⧸ coneIdeal J) := by
    intro I hI
    subst hI
    exact ringKrullDim_adicCompletion_maximalIdeal.symm
  rw [ringKrullDim_eq_of_ringEquiv (coneEquiv J hJ hJ1),
    key _ (coneQuot_map_maximalIdeal J hJ hJ1),
    Stacks.AdicCompletionDimension.ringKrullDim_quotient_localizationAtPrime J (irr K N) hle,
    ringKrullDim_quot_eq_height J hJ hJ1]


end KLOS.Bertini.Hartshorne.PN

end
