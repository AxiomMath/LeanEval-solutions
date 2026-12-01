module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7FreeHomology

@[expose] public section

/-!
# The free exceptional-subgroup compact-core branch

Once an exceptional infinite-index subgroup is known to be free, its
exceptional finite abelianization forces it to be noncommutative, and
elementary free-group theory supplies the two integral homology directions
needed by the checked low-index argument.
-/

open Group

namespace Submission.Section7FreeCompactCore

open Submission.BianchiPresentationGenerators
open Submission.Section7FreeHomology
open Submission.Section7PowerAbelianizationWitness

noncomputable section

/-- A free exceptional infinite subgroup supplies the compact-core
homology witness with the identity finite cover (and hence index one). -/
theorem boundedIndexTwoHomologyWitness_of_isFreeGroup
    (L : Subgroup PSL3) [Infinite L] [IsFreeGroup L]
    (hexceptional : Subsingleton (Abelianization L) ∨
      Nat.card (Abelianization L) = 3) :
    BoundedIndexTwoHomologyWitness L 12 := by
  have htwo : HasTwoIntegralHomologyDirections L :=
    hasTwoIntegralHomologyDirections_of_isFreeGroup_of_exceptional_abelianization
      L hexceptional
  refine ⟨⊤, inferInstance, ?_, ?_⟩
  · simp
  · exact hasTwoIntegralHomologyDirections_of_mulEquiv
      (Subgroup.topEquiv (G := L)).symm htwo

/-- The only geometric assertion needed by this route: exceptional,
finitely generated, infinite-index subgroups are free.  All subsequent
homology and finite-quotient work is formalized separately. -/
def InfiniteIndexExceptionalSubgroupsAreFree : Prop :=
  ∀ L : Subgroup PSL3,
    Group.FG L → Infinite L → L ≠ ⊤ → L.index = 0 →
      (Subsingleton (Abelianization L) ∨
        Nat.card (Abelianization L) = 3) →
      IsFreeGroup L

/-- The free-subgroup input implies the exact bounded two-homology input
consumed by the existing paper bridge. -/
theorem infiniteIndexExceptionalSubgroupsHaveBoundedTwoHomology_of_areFree
    (hfree : InfiniteIndexExceptionalSubgroupsAreFree) :
    InfiniteIndexExceptionalSubgroupsHaveBoundedTwoHomology 12 := by
  intro L hfg hinfinite hproper hindex hexceptional
  letI : Infinite L := hinfinite
  letI : IsFreeGroup L :=
    hfree L hfg hinfinite hproper hindex hexceptional
  exact boundedIndexTwoHomologyWitness_of_isFreeGroup L hexceptional

end

end Submission.Section7FreeCompactCore
