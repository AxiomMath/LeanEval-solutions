module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBFlatFrontierData

@[expose] public section

/-! Size-16 upper-grid cells for model B, row 11. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

private theorem degreeTwelve_modelB_row11_outcome_of_explicitWitness
    (root : Fin 12) (source target : PermTriple 12)
    (block : Fin 4 → Fin 4) (phase : Fin 4 → Fin 3)
    (htarget : target ∈ degreeTwelveFourCycleModels)
    (hblock : block ∈ fourBlockPermutations)
    (hphase : phase ∈ fourBlockPhases)
    (hcheck : decide (IsConjugatingFunctionScreened
      (degreeTwelveBCentralizerFunction block phase) source target) = true) :
    checkedOutcomeDegreeTwelveB root source = true := by
  simp only [checkedOutcomeDegreeTwelveB, Bool.or_eq_true]
  right; right; right; right
  rw [checkedAnyOrbitPairBalanced_eq_any, List.any_eq_true]
  refine ⟨target, htarget, ?_⟩
  simp only [hasDegreeTwelveBCentralizerRelabellingFast,
    checkedAnyOrbitPairBalanced_eq_any, List.any_eq_true]
  exact ⟨block, hblock, phase, hphase, hcheck⟩

private theorem degreeTwelve_modelB_row11_pair_176_356 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState356.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState356.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState356.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_357 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState357.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState357.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState357.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_358 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState358.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState358.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState358.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_359 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState359.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState359.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState359.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12D
    (![3, 0, 2, 1]) (![0, 1, 2, 1])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_356 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState356.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState356.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState356.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_357 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState357.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState357.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState357.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12G
    (![2, 1, 3, 0]) (![1, 1, 1, 0])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_358 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState358.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState358.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState358.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_359 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState359.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState359.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState359.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_356 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState356.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState356.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState356.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_357 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState357.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState357.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState357.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_358 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState358.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState358.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState358.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12G
    (![2, 0, 1, 3]) (![0, 0, 2, 2])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_359 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState359.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState359.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState359.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_356 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState356.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState356.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState356.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_357 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState357.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState357.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState357.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_358 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState358.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState358.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState358.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_359 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState359.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState359.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState359.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_360 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState360.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState360.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState360.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_361 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState361.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState361.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState361.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_362 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState362.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState362.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState362.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_363 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState363.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState363.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState363.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_360 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState360.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState360.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState360.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_361 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState361.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState361.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState361.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_362 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState362.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState362.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState362.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_363 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState363.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState363.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState363.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_360 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState360.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState360.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState360.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_361 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState361.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState361.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState361.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_362 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState362.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState362.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState362.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_363 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState363.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState363.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState363.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_360 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState360.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState360.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState360.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12D
    (![3, 0, 2, 1]) (![0, 1, 1, 1])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_361 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState361.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState361.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState361.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_362 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState362.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState362.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState362.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_363 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState363.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState363.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState363.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_364 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState364.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState364.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState364.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_365 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState365.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState365.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState365.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_366 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState366.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState366.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState366.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_367 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState367.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState367.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState367.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_364 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState364.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState364.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState364.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12G
    (![2, 3, 0, 1]) (![2, 0, 1, 1])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_365 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState365.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState365.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState365.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_366 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState366.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState366.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState366.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_367 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState367.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState367.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState367.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_364 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState364.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState364.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState364.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_365 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState365.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState365.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState365.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_366 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState366.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState366.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState366.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_367 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState367.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState367.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState367.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_364 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState364.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState364.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState364.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_365 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState365.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState365.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState365.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![1, 3, 2, 0]) (![1, 1, 0, 0])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_366 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState366.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState366.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState366.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_367 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState367.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState367.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState367.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_180_356 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState356.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState180.value degreeTwelveModelBFlatFrontierState356.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState356.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_180_357 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState357.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState180.value degreeTwelveModelBFlatFrontierState357.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState357.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_180_358 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState358.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState180.value degreeTwelveModelBFlatFrontierState358.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState358.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12G
    (![2, 1, 3, 0]) (![1, 1, 0, 0])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_180_359 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState359.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState180.value degreeTwelveModelBFlatFrontierState359.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState359.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_181_356 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState356.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState181.value degreeTwelveModelBFlatFrontierState356.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState356.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12G
    (![2, 0, 1, 3]) (![0, 0, 1, 2])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_181_357 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState357.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState181.value degreeTwelveModelBFlatFrontierState357.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState357.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_181_358 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState358.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState181.value degreeTwelveModelBFlatFrontierState358.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState358.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_181_359 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState359.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState181.value degreeTwelveModelBFlatFrontierState359.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState359.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_182_356 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState356.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState182.value degreeTwelveModelBFlatFrontierState356.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState356.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_182_357 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState357.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState182.value degreeTwelveModelBFlatFrontierState357.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState357.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_182_358 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState358.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState182.value degreeTwelveModelBFlatFrontierState358.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState358.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_182_359 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState359.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState182.value degreeTwelveModelBFlatFrontierState359.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState359.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_183_356 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState356.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState183.value degreeTwelveModelBFlatFrontierState356.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState356.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12G
    (![2, 1, 3, 0]) (![1, 1, 2, 0])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_183_357 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState357.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState183.value degreeTwelveModelBFlatFrontierState357.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState357.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_183_358 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState358.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState183.value degreeTwelveModelBFlatFrontierState358.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState358.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_183_359 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState359.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState183.value degreeTwelveModelBFlatFrontierState359.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState359.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_180_360 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState360.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState180.value degreeTwelveModelBFlatFrontierState360.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState360.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_180_361 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState361.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState180.value degreeTwelveModelBFlatFrontierState361.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState361.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_180_362 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState362.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState180.value degreeTwelveModelBFlatFrontierState362.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState362.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12G
    (![2, 3, 0, 1]) (![2, 0, 0, 1])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_180_363 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState363.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState180.value degreeTwelveModelBFlatFrontierState363.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState363.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_181_360 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState360.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState181.value degreeTwelveModelBFlatFrontierState360.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState360.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_181_361 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState361.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState181.value degreeTwelveModelBFlatFrontierState361.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState361.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_181_362 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState362.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState181.value degreeTwelveModelBFlatFrontierState362.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState362.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_181_363 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState363.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState181.value degreeTwelveModelBFlatFrontierState363.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState363.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_182_360 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState360.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState182.value degreeTwelveModelBFlatFrontierState360.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState360.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_182_361 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState361.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState182.value degreeTwelveModelBFlatFrontierState361.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState361.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12D
    (![3, 0, 2, 1]) (![0, 1, 0, 1])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_182_362 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState362.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState182.value degreeTwelveModelBFlatFrontierState362.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState362.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_182_363 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState363.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState182.value degreeTwelveModelBFlatFrontierState363.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState363.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_183_360 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState360.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState183.value degreeTwelveModelBFlatFrontierState360.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState360.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_183_361 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState361.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState183.value degreeTwelveModelBFlatFrontierState361.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState361.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_183_362 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState362.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState183.value degreeTwelveModelBFlatFrontierState362.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState362.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_183_363 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState363.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState183.value degreeTwelveModelBFlatFrontierState363.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState363.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12G
    (![2, 3, 0, 1]) (![2, 0, 2, 1])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_356 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState356.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState356.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState356.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_357 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState357.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState357.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState357.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12G
    (![2, 0, 1, 3]) (![0, 0, 0, 2])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_358 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState358.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState358.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState358.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_359 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState359.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState359.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState359.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_356 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState356.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState356.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState356.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_357 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState357.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState357.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState357.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_358 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState358.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState358.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState358.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_359 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState359.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState359.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState359.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_356 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState356.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState356.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState356.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_357 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState357.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState357.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState357.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_358 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState358.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState358.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState358.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_359 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState359.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState359.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState359.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_356 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState356.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState356.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState356.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_357 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState357.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState357.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState357.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_358 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState358.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState358.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState358.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_359 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState359.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState359.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState359.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_360 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState360.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState360.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState360.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_361 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState361.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState361.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState361.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_362 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState362.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState362.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState362.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_363 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState363.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState363.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState363.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_360 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState360.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState360.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState360.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_361 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState361.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState361.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState361.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_362 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState362.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState362.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState362.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_363 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState363.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState363.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState363.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![0, 2, 1, 3]) (![1, 2, 0, 0])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_360 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState360.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState360.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState360.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_361 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState361.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState361.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState361.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_362 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState362.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState362.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState362.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_363 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState363.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState363.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState363.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_360 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState360.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState360.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState360.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_361 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState361.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState361.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState361.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_362 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState362.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState362.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState362.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![0, 2, 1, 3]) (![1, 2, 1, 0])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_363 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState363.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState363.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState363.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_364 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState364.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState364.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState364.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_365 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState365.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState365.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState365.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_366 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState366.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState366.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState366.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![0, 3, 1, 2]) (![2, 2, 1, 1])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_367 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState367.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState367.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState367.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_364 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState364.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState364.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState364.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_365 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState365.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState365.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState365.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_366 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState366.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState366.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState366.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12E
    (![3, 0, 1, 2]) (![0, 1, 1, 2])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_367 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState367.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState367.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState367.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_364 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState364.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState364.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState364.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![0, 2, 1, 3]) (![1, 2, 2, 0])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_365 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState365.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState365.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState365.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_366 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState366.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState366.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState366.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_367 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState367.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState367.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState367.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_364 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState364.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState364.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState364.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_365 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState365.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState365.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState365.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_366 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState366.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState366.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState366.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_367 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState367.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState367.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState367.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_356 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState356.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState356.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState356.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_357 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState357.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState357.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState357.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_358 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState358.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState358.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState358.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_359 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState359.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState359.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState359.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_356 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState356.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState356.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState356.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_357 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState357.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState357.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState357.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_358 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState358.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState358.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState358.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_359 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState359.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState359.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState359.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![1, 0, 2, 3]) (![0, 2, 0, 1])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_356 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState356.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState356.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState356.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_357 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState357.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState357.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState357.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_358 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState358.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState358.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState358.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_359 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState359.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState359.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState359.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_356 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState356.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState356.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState356.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_357 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState357.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState357.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState357.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_358 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState358.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState358.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState358.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_359 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState359.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState359.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState359.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_360 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState360.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState360.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState360.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_361 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState361.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState361.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState361.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![1, 0, 2, 3]) (![0, 2, 1, 1])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_362 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState362.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState362.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState362.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_363 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState363.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState363.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState363.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_360 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState360.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState360.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState360.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_361 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState361.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState361.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState361.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_362 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState362.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState362.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState362.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_363 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState363.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState363.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState363.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_360 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState360.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState360.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState360.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![1, 0, 2, 3]) (![0, 2, 2, 1])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_361 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState361.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState361.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState361.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_362 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState362.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState362.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState362.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_363 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState363.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState363.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState363.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_360 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState360.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState360.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState360.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_361 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState361.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState361.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState361.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_362 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState362.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState362.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState362.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_363 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState363.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState363.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState363.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_364 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState364.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState364.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState364.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_365 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState365.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState365.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState365.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_366 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState366.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState366.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState366.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_367 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState367.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState367.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState367.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_364 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState364.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState364.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState364.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_365 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState365.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState365.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState365.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_366 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState366.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState366.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState366.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_367 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState367.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState367.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState367.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_364 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState364.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState364.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState364.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_365 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState365.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState365.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState365.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_366 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState366.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState366.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState366.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_367 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState367.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState367.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState367.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12G
    (![0, 3, 2, 1]) (![2, 2, 1, 2])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_364 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState364.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState364.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState364.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_365 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState365.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState365.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState365.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_366 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState366.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState366.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState366.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_367 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState367.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState367.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState367.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_22_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).take 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_22_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).drop 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState176, degreeTwelveModelBFlatFrontierState177, degreeTwelveModelBFlatFrontierState178, degreeTwelveModelBFlatFrontierState179] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState356, degreeTwelveModelBFlatFrontierState357, degreeTwelveModelBFlatFrontierState358, degreeTwelveModelBFlatFrontierState359] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_176_356
  · exact degreeTwelve_modelB_row11_pair_176_357
  · exact degreeTwelve_modelB_row11_pair_176_358
  · exact degreeTwelve_modelB_row11_pair_176_359
  · exact degreeTwelve_modelB_row11_pair_177_356
  · exact degreeTwelve_modelB_row11_pair_177_357
  · exact degreeTwelve_modelB_row11_pair_177_358
  · exact degreeTwelve_modelB_row11_pair_177_359
  · exact degreeTwelve_modelB_row11_pair_178_356
  · exact degreeTwelve_modelB_row11_pair_178_357
  · exact degreeTwelve_modelB_row11_pair_178_358
  · exact degreeTwelve_modelB_row11_pair_178_359
  · exact degreeTwelve_modelB_row11_pair_179_356
  · exact degreeTwelve_modelB_row11_pair_179_357
  · exact degreeTwelve_modelB_row11_pair_179_358
  · exact degreeTwelve_modelB_row11_pair_179_359

private theorem degreeTwelve_modelB_explicitUpperCell_11_22_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).take 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState176, degreeTwelveModelBFlatFrontierState177, degreeTwelveModelBFlatFrontierState178, degreeTwelveModelBFlatFrontierState179] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState360, degreeTwelveModelBFlatFrontierState361, degreeTwelveModelBFlatFrontierState362, degreeTwelveModelBFlatFrontierState363] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_176_360
  · exact degreeTwelve_modelB_row11_pair_176_361
  · exact degreeTwelve_modelB_row11_pair_176_362
  · exact degreeTwelve_modelB_row11_pair_176_363
  · exact degreeTwelve_modelB_row11_pair_177_360
  · exact degreeTwelve_modelB_row11_pair_177_361
  · exact degreeTwelve_modelB_row11_pair_177_362
  · exact degreeTwelve_modelB_row11_pair_177_363
  · exact degreeTwelve_modelB_row11_pair_178_360
  · exact degreeTwelve_modelB_row11_pair_178_361
  · exact degreeTwelve_modelB_row11_pair_178_362
  · exact degreeTwelve_modelB_row11_pair_178_363
  · exact degreeTwelve_modelB_row11_pair_179_360
  · exact degreeTwelve_modelB_row11_pair_179_361
  · exact degreeTwelve_modelB_row11_pair_179_362
  · exact degreeTwelve_modelB_row11_pair_179_363

private theorem degreeTwelve_modelB_explicitUpperCell_11_22_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).drop 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState176, degreeTwelveModelBFlatFrontierState177, degreeTwelveModelBFlatFrontierState178, degreeTwelveModelBFlatFrontierState179] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState364, degreeTwelveModelBFlatFrontierState365, degreeTwelveModelBFlatFrontierState366, degreeTwelveModelBFlatFrontierState367] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_176_364
  · exact degreeTwelve_modelB_row11_pair_176_365
  · exact degreeTwelve_modelB_row11_pair_176_366
  · exact degreeTwelve_modelB_row11_pair_176_367
  · exact degreeTwelve_modelB_row11_pair_177_364
  · exact degreeTwelve_modelB_row11_pair_177_365
  · exact degreeTwelve_modelB_row11_pair_177_366
  · exact degreeTwelve_modelB_row11_pair_177_367
  · exact degreeTwelve_modelB_row11_pair_178_364
  · exact degreeTwelve_modelB_row11_pair_178_365
  · exact degreeTwelve_modelB_row11_pair_178_366
  · exact degreeTwelve_modelB_row11_pair_178_367
  · exact degreeTwelve_modelB_row11_pair_179_364
  · exact degreeTwelve_modelB_row11_pair_179_365
  · exact degreeTwelve_modelB_row11_pair_179_366
  · exact degreeTwelve_modelB_row11_pair_179_367

private theorem degreeTwelve_modelB_explicitUpperCell_11_22_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).take 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_22_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).drop 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState180, degreeTwelveModelBFlatFrontierState181, degreeTwelveModelBFlatFrontierState182, degreeTwelveModelBFlatFrontierState183] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState356, degreeTwelveModelBFlatFrontierState357, degreeTwelveModelBFlatFrontierState358, degreeTwelveModelBFlatFrontierState359] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_180_356
  · exact degreeTwelve_modelB_row11_pair_180_357
  · exact degreeTwelve_modelB_row11_pair_180_358
  · exact degreeTwelve_modelB_row11_pair_180_359
  · exact degreeTwelve_modelB_row11_pair_181_356
  · exact degreeTwelve_modelB_row11_pair_181_357
  · exact degreeTwelve_modelB_row11_pair_181_358
  · exact degreeTwelve_modelB_row11_pair_181_359
  · exact degreeTwelve_modelB_row11_pair_182_356
  · exact degreeTwelve_modelB_row11_pair_182_357
  · exact degreeTwelve_modelB_row11_pair_182_358
  · exact degreeTwelve_modelB_row11_pair_182_359
  · exact degreeTwelve_modelB_row11_pair_183_356
  · exact degreeTwelve_modelB_row11_pair_183_357
  · exact degreeTwelve_modelB_row11_pair_183_358
  · exact degreeTwelve_modelB_row11_pair_183_359

private theorem degreeTwelve_modelB_explicitUpperCell_11_22_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).take 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState180, degreeTwelveModelBFlatFrontierState181, degreeTwelveModelBFlatFrontierState182, degreeTwelveModelBFlatFrontierState183] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState360, degreeTwelveModelBFlatFrontierState361, degreeTwelveModelBFlatFrontierState362, degreeTwelveModelBFlatFrontierState363] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_180_360
  · exact degreeTwelve_modelB_row11_pair_180_361
  · exact degreeTwelve_modelB_row11_pair_180_362
  · exact degreeTwelve_modelB_row11_pair_180_363
  · exact degreeTwelve_modelB_row11_pair_181_360
  · exact degreeTwelve_modelB_row11_pair_181_361
  · exact degreeTwelve_modelB_row11_pair_181_362
  · exact degreeTwelve_modelB_row11_pair_181_363
  · exact degreeTwelve_modelB_row11_pair_182_360
  · exact degreeTwelve_modelB_row11_pair_182_361
  · exact degreeTwelve_modelB_row11_pair_182_362
  · exact degreeTwelve_modelB_row11_pair_182_363
  · exact degreeTwelve_modelB_row11_pair_183_360
  · exact degreeTwelve_modelB_row11_pair_183_361
  · exact degreeTwelve_modelB_row11_pair_183_362
  · exact degreeTwelve_modelB_row11_pair_183_363

private theorem degreeTwelve_modelB_explicitUpperCell_11_22_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).drop 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_22_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).take 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_22_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).drop 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState184, degreeTwelveModelBFlatFrontierState185, degreeTwelveModelBFlatFrontierState186, degreeTwelveModelBFlatFrontierState187] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState356, degreeTwelveModelBFlatFrontierState357, degreeTwelveModelBFlatFrontierState358, degreeTwelveModelBFlatFrontierState359] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_184_356
  · exact degreeTwelve_modelB_row11_pair_184_357
  · exact degreeTwelve_modelB_row11_pair_184_358
  · exact degreeTwelve_modelB_row11_pair_184_359
  · exact degreeTwelve_modelB_row11_pair_185_356
  · exact degreeTwelve_modelB_row11_pair_185_357
  · exact degreeTwelve_modelB_row11_pair_185_358
  · exact degreeTwelve_modelB_row11_pair_185_359
  · exact degreeTwelve_modelB_row11_pair_186_356
  · exact degreeTwelve_modelB_row11_pair_186_357
  · exact degreeTwelve_modelB_row11_pair_186_358
  · exact degreeTwelve_modelB_row11_pair_186_359
  · exact degreeTwelve_modelB_row11_pair_187_356
  · exact degreeTwelve_modelB_row11_pair_187_357
  · exact degreeTwelve_modelB_row11_pair_187_358
  · exact degreeTwelve_modelB_row11_pair_187_359

private theorem degreeTwelve_modelB_explicitUpperCell_11_22_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).take 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState184, degreeTwelveModelBFlatFrontierState185, degreeTwelveModelBFlatFrontierState186, degreeTwelveModelBFlatFrontierState187] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState360, degreeTwelveModelBFlatFrontierState361, degreeTwelveModelBFlatFrontierState362, degreeTwelveModelBFlatFrontierState363] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_184_360
  · exact degreeTwelve_modelB_row11_pair_184_361
  · exact degreeTwelve_modelB_row11_pair_184_362
  · exact degreeTwelve_modelB_row11_pair_184_363
  · exact degreeTwelve_modelB_row11_pair_185_360
  · exact degreeTwelve_modelB_row11_pair_185_361
  · exact degreeTwelve_modelB_row11_pair_185_362
  · exact degreeTwelve_modelB_row11_pair_185_363
  · exact degreeTwelve_modelB_row11_pair_186_360
  · exact degreeTwelve_modelB_row11_pair_186_361
  · exact degreeTwelve_modelB_row11_pair_186_362
  · exact degreeTwelve_modelB_row11_pair_186_363
  · exact degreeTwelve_modelB_row11_pair_187_360
  · exact degreeTwelve_modelB_row11_pair_187_361
  · exact degreeTwelve_modelB_row11_pair_187_362
  · exact degreeTwelve_modelB_row11_pair_187_363

private theorem degreeTwelve_modelB_explicitUpperCell_11_22_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).drop 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState184, degreeTwelveModelBFlatFrontierState185, degreeTwelveModelBFlatFrontierState186, degreeTwelveModelBFlatFrontierState187] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState364, degreeTwelveModelBFlatFrontierState365, degreeTwelveModelBFlatFrontierState366, degreeTwelveModelBFlatFrontierState367] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_184_364
  · exact degreeTwelve_modelB_row11_pair_184_365
  · exact degreeTwelve_modelB_row11_pair_184_366
  · exact degreeTwelve_modelB_row11_pair_184_367
  · exact degreeTwelve_modelB_row11_pair_185_364
  · exact degreeTwelve_modelB_row11_pair_185_365
  · exact degreeTwelve_modelB_row11_pair_185_366
  · exact degreeTwelve_modelB_row11_pair_185_367
  · exact degreeTwelve_modelB_row11_pair_186_364
  · exact degreeTwelve_modelB_row11_pair_186_365
  · exact degreeTwelve_modelB_row11_pair_186_366
  · exact degreeTwelve_modelB_row11_pair_186_367
  · exact degreeTwelve_modelB_row11_pair_187_364
  · exact degreeTwelve_modelB_row11_pair_187_365
  · exact degreeTwelve_modelB_row11_pair_187_366
  · exact degreeTwelve_modelB_row11_pair_187_367

private theorem degreeTwelve_modelB_explicitUpperCell_11_22_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).take 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_22_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).drop 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState188, degreeTwelveModelBFlatFrontierState189, degreeTwelveModelBFlatFrontierState190, degreeTwelveModelBFlatFrontierState191] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState356, degreeTwelveModelBFlatFrontierState357, degreeTwelveModelBFlatFrontierState358, degreeTwelveModelBFlatFrontierState359] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_188_356
  · exact degreeTwelve_modelB_row11_pair_188_357
  · exact degreeTwelve_modelB_row11_pair_188_358
  · exact degreeTwelve_modelB_row11_pair_188_359
  · exact degreeTwelve_modelB_row11_pair_189_356
  · exact degreeTwelve_modelB_row11_pair_189_357
  · exact degreeTwelve_modelB_row11_pair_189_358
  · exact degreeTwelve_modelB_row11_pair_189_359
  · exact degreeTwelve_modelB_row11_pair_190_356
  · exact degreeTwelve_modelB_row11_pair_190_357
  · exact degreeTwelve_modelB_row11_pair_190_358
  · exact degreeTwelve_modelB_row11_pair_190_359
  · exact degreeTwelve_modelB_row11_pair_191_356
  · exact degreeTwelve_modelB_row11_pair_191_357
  · exact degreeTwelve_modelB_row11_pair_191_358
  · exact degreeTwelve_modelB_row11_pair_191_359

private theorem degreeTwelve_modelB_explicitUpperCell_11_22_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).take 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState188, degreeTwelveModelBFlatFrontierState189, degreeTwelveModelBFlatFrontierState190, degreeTwelveModelBFlatFrontierState191] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState360, degreeTwelveModelBFlatFrontierState361, degreeTwelveModelBFlatFrontierState362, degreeTwelveModelBFlatFrontierState363] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_188_360
  · exact degreeTwelve_modelB_row11_pair_188_361
  · exact degreeTwelve_modelB_row11_pair_188_362
  · exact degreeTwelve_modelB_row11_pair_188_363
  · exact degreeTwelve_modelB_row11_pair_189_360
  · exact degreeTwelve_modelB_row11_pair_189_361
  · exact degreeTwelve_modelB_row11_pair_189_362
  · exact degreeTwelve_modelB_row11_pair_189_363
  · exact degreeTwelve_modelB_row11_pair_190_360
  · exact degreeTwelve_modelB_row11_pair_190_361
  · exact degreeTwelve_modelB_row11_pair_190_362
  · exact degreeTwelve_modelB_row11_pair_190_363
  · exact degreeTwelve_modelB_row11_pair_191_360
  · exact degreeTwelve_modelB_row11_pair_191_361
  · exact degreeTwelve_modelB_row11_pair_191_362
  · exact degreeTwelve_modelB_row11_pair_191_363

private theorem degreeTwelve_modelB_explicitUpperCell_11_22_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).drop 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState188, degreeTwelveModelBFlatFrontierState189, degreeTwelveModelBFlatFrontierState190, degreeTwelveModelBFlatFrontierState191] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState364, degreeTwelveModelBFlatFrontierState365, degreeTwelveModelBFlatFrontierState366, degreeTwelveModelBFlatFrontierState367] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_188_364
  · exact degreeTwelve_modelB_row11_pair_188_365
  · exact degreeTwelve_modelB_row11_pair_188_366
  · exact degreeTwelve_modelB_row11_pair_188_367
  · exact degreeTwelve_modelB_row11_pair_189_364
  · exact degreeTwelve_modelB_row11_pair_189_365
  · exact degreeTwelve_modelB_row11_pair_189_366
  · exact degreeTwelve_modelB_row11_pair_189_367
  · exact degreeTwelve_modelB_row11_pair_190_364
  · exact degreeTwelve_modelB_row11_pair_190_365
  · exact degreeTwelve_modelB_row11_pair_190_366
  · exact degreeTwelve_modelB_row11_pair_190_367
  · exact degreeTwelve_modelB_row11_pair_191_364
  · exact degreeTwelve_modelB_row11_pair_191_365
  · exact degreeTwelve_modelB_row11_pair_191_366
  · exact degreeTwelve_modelB_row11_pair_191_367

theorem degreeTwelve_modelB_explicitUpperCell_11_22 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock11
      degreeTwelveModelBFrontierBlock22 = true := by
  rw [degreeTwelve_modelB_frontierBlock11_eq_flat, degreeTwelve_modelB_frontierBlock22_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_11_22_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_11_22_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_11_22_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_11_22_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_11_22_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_11_22_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_11_22_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_11_22_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_11_22_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_11_22_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_11_22_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_11_22_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_11_22_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_11_22_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_11_22_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_11_22_shard_3_3

end

end Submission.Section7LowIndexSearch
