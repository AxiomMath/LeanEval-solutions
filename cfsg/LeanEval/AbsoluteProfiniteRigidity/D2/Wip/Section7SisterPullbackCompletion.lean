module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FiniteIndexCompletionCorrespondencePullback
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterFiniteIndex

@[expose] public section

/-!
# The Section 7 sister pullback completion

The completion correspondent of the sister subgroup's intersection with a
representation range has the same profinite completion as the literal
preimage of the sister subgroup in the represented group.
-/

namespace Submission.Section7SisterPullbackCompletion

open AbsoluteProfiniteRigidity
open Submission.BianchiPresentationGenerators
open Submission.FiniteIndexCompletionCorrespondence
open Submission.FiniteIndexCompletionCorrespondencePullback
open Submission.Section7SisterFiniteIndex

noncomputable section

/-- Section 7 specialization of the full-preimage correspondence theorem. -/
noncomputable def correspondingSisterCompletionEquivPreimage
    {Lambda : Type} [Group Lambda]
    (e : profiniteCompletion PSL3 ≃ₜ* profiniteCompletion Lambda)
    (rho : Lambda →* PSL3) :
    profiniteCompletion
        (correspondingFiniteIndexSubgroup e rho
          (sisterSubgroup.subgroupOf rho.range)) ≃ₜ*
      profiniteCompletion (Subgroup.comap rho sisterSubgroup) :=
  correspondingCompletionEquivComap e rho sisterSubgroup

end

end Submission.Section7SisterPullbackCompletion
