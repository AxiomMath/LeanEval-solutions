module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7NielsenPeripheralAssembly
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterNielsenInvariance
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterNielsenGeneration
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterPeriodicConjugacyPeripheral

@[expose] public section

/-! The explicit sister-monodromy rank-two invariant-subgroup theorem. -/
namespace Submission.SisterRankTwoInvariantInput

open Submission.Section7NielsenPeripheralAssembly
open Submission.Section7RankTwoInvariantAssembly
open Submission.SisterBundleMappingTorus

theorem invariant_subgroup_eq_top
    (U : Subgroup FibreGroup) (e : FibreGroup ≃* U) (g : FibreGroup) (d : ℕ)
    (hd : 0 < d)
    (hmap : U.map (MulAut.conj g * sisterMonodromyAut ^ d).toMonoidHom = U) :
    U = ⊤ :=
  SisterRankTwoPeripheralReduction.invariant_subgroup_eq_top
    SisterNielsenInvariance.nielsenBoundaryPreserving
    SisterPeriodicConjugacyPeripheral.periodicConjugacyPeripheral
    SisterNielsenGeneration.nielsenCommutatorGenerates U e g d hd hmap

theorem sisterRankTwoInvariantSubgroupFiniteIndex :
    SisterRankTwoInvariantSubgroupFiniteIndex :=
  sisterRankTwoInvariantSubgroupFiniteIndex_of_word_inputs
    SisterNielsenInvariance.nielsenBoundaryPreserving
    SisterPeriodicConjugacyPeripheral.periodicConjugacyPeripheral
    SisterNielsenGeneration.nielsenCommutatorGenerates

end Submission.SisterRankTwoInvariantInput
