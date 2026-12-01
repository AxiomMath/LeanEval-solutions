module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FreeGroupBoundaryGenerates
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterRankTwoPeripheralReduction

@[expose] public section

/-! Unconditional converse Nielsen criterion for the actual sister fibre. -/

namespace Submission.SisterNielsenGeneration

open Submission.SisterBundleMappingTorus
open Submission.SisterPeripheralConjugacy
open Submission.SisterRankTwoPeripheralReduction

/-- A pair whose commutator is conjugate to either orientation of the actual
peripheral commutator generates the entire sister fibre. -/
theorem nielsenCommutatorGenerates : NielsenCommutatorGenerates := by
  intro x y h
  exact Submission.FreeGroupBoundaryGenerates.generates_of_commutator_unorientedConj_boundary
    x y h

end Submission.SisterNielsenGeneration
