module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.BianchiAutomaticContinuity
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.StrongCompleteBaire

@[expose] public section

/-!
# Baire-category automatic-continuity endpoint for the Bianchi completion

This is the strongest single-property endpoint furnished by the Baire
argument: it is enough to prove that every nonzero algebraic power subgroup
of the fixed Bianchi completion has finite index.  No independent bounded
power-width hypothesis is then needed at the profinite level.
-/

namespace Submission.BianchiAutomaticContinuity

open AbsoluteProfiniteRigidity
open AbsoluteProfiniteRigidity.BianchiContinuityAssembly
open Submission.StrongCompleteAttempt

noncomputable section

/-- The consolidated algebraic Nikolov--Segal input for the one fixed
Bianchi completion. -/
def FiniteIndexBianchiCompletionPowerSubgroups : Prop :=
  HasFiniteIndexPowerSubgroups
    (ProfiniteGrp.ProfiniteCompletion.completion
      (.mk (BianchiGroup 3)))

/-- Finite index of all nonzero algebraic power subgroups implies exactly
the automatic continuity needed by the final Bianchi rigidity assembly. -/
theorem completionEquivalenceContinuityInput_of_finiteIndexPowerSubgroups_baire
    (hindex : FiniteIndexBianchiCompletionPowerSubgroups) :
    CompletionEquivalenceContinuityInput := by
  apply completionEquivalenceContinuityInput_of_stronglyComplete
  exact stronglyComplete_of_finiteIndexPowerSubgroups_baire
    (ProfiniteGrp.ProfiniteCompletion.completion
      (.mk (BianchiGroup 3))) hindex

end

end Submission.BianchiAutomaticContinuity
