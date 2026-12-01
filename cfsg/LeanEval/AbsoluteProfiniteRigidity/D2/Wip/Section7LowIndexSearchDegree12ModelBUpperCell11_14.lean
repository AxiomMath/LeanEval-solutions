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

private theorem degreeTwelve_modelB_row11_pair_176_224 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState224.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState224.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState224.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![0, 1, 2, 3]) (![0, 2, 0, 0])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_225 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState225.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState225.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState225.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_226 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState226.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState226.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState226.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_227 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState227.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState227.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState227.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_224 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState224.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState224.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState224.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_225 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState225.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState225.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState225.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_226 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState226.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState226.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState226.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_227 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState227.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState227.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState227.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![0, 1, 2, 3]) (![0, 2, 0, 2])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_224 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState224.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState224.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState224.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_225 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState225.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState225.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState225.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_226 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState226.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState226.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState226.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_227 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState227.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState227.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState227.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_224 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState224.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState224.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState224.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_225 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState225.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState225.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState225.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![0, 1, 2, 3]) (![0, 2, 2, 0])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_226 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState226.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState226.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState226.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_227 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState227.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState227.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState227.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_228 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState228.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState228.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState228.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_229 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState229.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState229.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState229.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_230 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState230.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState230.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState230.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_231 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState231.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState231.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState231.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_228 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState228.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState228.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState228.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_229 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState229.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState229.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState229.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_230 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState230.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState230.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState230.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_231 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState231.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState231.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState231.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_228 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState228.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState228.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState228.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_229 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState229.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState229.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState229.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_230 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState230.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState230.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState230.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![0, 1, 2, 3]) (![0, 2, 0, 1])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_231 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState231.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState231.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState231.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_228 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState228.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState228.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState228.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_229 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState229.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState229.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState229.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_230 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState230.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState230.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState230.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_231 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState231.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState231.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState231.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_180_224 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState224.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState180.value degreeTwelveModelBFlatFrontierState224.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState224.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_180_225 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState225.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState180.value degreeTwelveModelBFlatFrontierState225.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState225.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_180_226 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState226.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState180.value degreeTwelveModelBFlatFrontierState226.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState226.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_180_227 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState227.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState180.value degreeTwelveModelBFlatFrontierState227.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState227.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_181_224 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState224.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState181.value degreeTwelveModelBFlatFrontierState224.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState224.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_181_225 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState225.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState181.value degreeTwelveModelBFlatFrontierState225.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState225.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_181_226 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState226.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState181.value degreeTwelveModelBFlatFrontierState226.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState226.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_181_227 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState227.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState181.value degreeTwelveModelBFlatFrontierState227.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState227.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_182_224 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState224.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState182.value degreeTwelveModelBFlatFrontierState224.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState224.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_182_225 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState225.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState182.value degreeTwelveModelBFlatFrontierState225.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState225.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_182_226 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState226.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState182.value degreeTwelveModelBFlatFrontierState226.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState226.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_182_227 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState227.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState182.value degreeTwelveModelBFlatFrontierState227.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState227.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_183_224 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState224.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState183.value degreeTwelveModelBFlatFrontierState224.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState224.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_183_225 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState225.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState183.value degreeTwelveModelBFlatFrontierState225.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState225.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_183_226 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState226.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState183.value degreeTwelveModelBFlatFrontierState226.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState226.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![0, 1, 2, 3]) (![0, 2, 1, 2])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_183_227 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState227.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState183.value degreeTwelveModelBFlatFrontierState227.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState227.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_180_228 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState228.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState180.value degreeTwelveModelBFlatFrontierState228.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState228.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![0, 1, 2, 3]) (![0, 2, 2, 2])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_180_229 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState229.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState180.value degreeTwelveModelBFlatFrontierState229.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState229.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_180_230 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState230.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState180.value degreeTwelveModelBFlatFrontierState230.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState230.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_180_231 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState231.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState180.value degreeTwelveModelBFlatFrontierState231.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState231.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_181_228 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState228.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState181.value degreeTwelveModelBFlatFrontierState228.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState228.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_181_229 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState229.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState181.value degreeTwelveModelBFlatFrontierState229.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState229.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_181_230 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState230.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState181.value degreeTwelveModelBFlatFrontierState230.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState230.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_181_231 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState231.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState181.value degreeTwelveModelBFlatFrontierState231.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState231.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![0, 1, 2, 3]) (![0, 2, 2, 1])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_182_228 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState228.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState182.value degreeTwelveModelBFlatFrontierState228.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState228.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_182_229 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState229.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState182.value degreeTwelveModelBFlatFrontierState229.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState229.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_182_230 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState230.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState182.value degreeTwelveModelBFlatFrontierState230.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState230.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_182_231 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState231.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState182.value degreeTwelveModelBFlatFrontierState231.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState231.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_183_228 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState228.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState183.value degreeTwelveModelBFlatFrontierState228.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState228.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_183_229 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState229.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState183.value degreeTwelveModelBFlatFrontierState229.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState229.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_183_230 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState230.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState183.value degreeTwelveModelBFlatFrontierState230.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState230.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_183_231 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState231.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState183.value degreeTwelveModelBFlatFrontierState231.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState231.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_224 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState224.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState224.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState224.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_225 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState225.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState225.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState225.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_226 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState226.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState226.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState226.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_227 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState227.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState227.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState227.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_224 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState224.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState224.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState224.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_225 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState225.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState225.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState225.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_226 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState226.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState226.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState226.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_227 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState227.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState227.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState227.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_224 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState224.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState224.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState224.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12D
    (![0, 3, 2, 1]) (![2, 2, 2, 0])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_225 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState225.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState225.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState225.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_226 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState226.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState226.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState226.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_227 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState227.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState227.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState227.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_224 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState224.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState224.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState224.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_225 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState225.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState225.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState225.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12D
    (![0, 3, 2, 1]) (![2, 2, 1, 0])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_226 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState226.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState226.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState226.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_227 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState227.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState227.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState227.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_228 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState228.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState228.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState228.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_229 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState229.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState229.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState229.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![0, 1, 2, 3]) (![0, 2, 1, 1])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_230 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState230.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState230.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState230.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_231 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState231.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState231.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState231.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_228 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState228.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState228.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState228.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_229 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState229.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState229.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState229.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_230 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState230.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState230.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState230.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_231 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState231.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState231.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState231.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_228 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState228.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState228.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState228.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_229 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState229.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState229.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState229.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_230 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState230.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState230.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState230.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_231 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState231.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState231.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState231.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_228 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState228.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState228.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState228.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_229 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState229.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState229.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState229.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_230 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState230.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState230.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState230.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_231 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState231.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState231.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState231.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_224 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState224.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState224.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState224.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_225 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState225.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState225.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState225.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_226 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState226.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState226.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState226.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12D
    (![0, 3, 2, 1]) (![2, 2, 0, 2])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_227 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState227.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState227.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState227.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_224 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState224.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState224.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState224.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_225 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState225.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState225.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState225.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_226 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState226.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState226.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState226.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_227 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState227.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState227.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState227.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12D
    (![0, 3, 2, 1]) (![2, 2, 2, 2])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_224 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState224.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState224.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState224.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_225 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState225.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState225.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState225.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_226 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState226.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState226.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState226.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_227 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState227.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState227.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState227.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_224 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState224.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState224.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState224.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_225 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState225.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState225.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState225.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_226 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState226.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState226.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState226.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_227 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState227.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState227.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState227.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_228 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState228.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState228.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState228.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_229 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState229.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState229.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState229.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_230 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState230.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState230.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState230.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_231 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState231.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState231.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState231.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_228 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState228.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState228.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState228.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_229 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState229.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState229.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState229.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_230 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState230.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState230.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState230.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_231 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState231.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState231.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState231.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_228 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState228.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState228.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState228.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12D
    (![0, 3, 2, 1]) (![2, 2, 1, 2])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_229 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState229.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState229.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState229.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_230 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState230.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState230.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState230.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_231 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState231.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState231.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState231.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_228 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState228.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState228.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState228.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_229 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState229.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState229.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState229.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12D
    (![0, 3, 2, 1]) (![2, 2, 0, 1])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_230 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState230.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState230.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState230.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_231 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState231.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState231.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState231.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_14_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState176, degreeTwelveModelBFlatFrontierState177, degreeTwelveModelBFlatFrontierState178, degreeTwelveModelBFlatFrontierState179] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState224, degreeTwelveModelBFlatFrontierState225, degreeTwelveModelBFlatFrontierState226, degreeTwelveModelBFlatFrontierState227] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_176_224
  · exact degreeTwelve_modelB_row11_pair_176_225
  · exact degreeTwelve_modelB_row11_pair_176_226
  · exact degreeTwelve_modelB_row11_pair_176_227
  · exact degreeTwelve_modelB_row11_pair_177_224
  · exact degreeTwelve_modelB_row11_pair_177_225
  · exact degreeTwelve_modelB_row11_pair_177_226
  · exact degreeTwelve_modelB_row11_pair_177_227
  · exact degreeTwelve_modelB_row11_pair_178_224
  · exact degreeTwelve_modelB_row11_pair_178_225
  · exact degreeTwelve_modelB_row11_pair_178_226
  · exact degreeTwelve_modelB_row11_pair_178_227
  · exact degreeTwelve_modelB_row11_pair_179_224
  · exact degreeTwelve_modelB_row11_pair_179_225
  · exact degreeTwelve_modelB_row11_pair_179_226
  · exact degreeTwelve_modelB_row11_pair_179_227

private theorem degreeTwelve_modelB_explicitUpperCell_11_14_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState176, degreeTwelveModelBFlatFrontierState177, degreeTwelveModelBFlatFrontierState178, degreeTwelveModelBFlatFrontierState179] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState228, degreeTwelveModelBFlatFrontierState229, degreeTwelveModelBFlatFrontierState230, degreeTwelveModelBFlatFrontierState231] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_176_228
  · exact degreeTwelve_modelB_row11_pair_176_229
  · exact degreeTwelve_modelB_row11_pair_176_230
  · exact degreeTwelve_modelB_row11_pair_176_231
  · exact degreeTwelve_modelB_row11_pair_177_228
  · exact degreeTwelve_modelB_row11_pair_177_229
  · exact degreeTwelve_modelB_row11_pair_177_230
  · exact degreeTwelve_modelB_row11_pair_177_231
  · exact degreeTwelve_modelB_row11_pair_178_228
  · exact degreeTwelve_modelB_row11_pair_178_229
  · exact degreeTwelve_modelB_row11_pair_178_230
  · exact degreeTwelve_modelB_row11_pair_178_231
  · exact degreeTwelve_modelB_row11_pair_179_228
  · exact degreeTwelve_modelB_row11_pair_179_229
  · exact degreeTwelve_modelB_row11_pair_179_230
  · exact degreeTwelve_modelB_row11_pair_179_231

private theorem degreeTwelve_modelB_explicitUpperCell_11_14_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_14_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_14_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState180, degreeTwelveModelBFlatFrontierState181, degreeTwelveModelBFlatFrontierState182, degreeTwelveModelBFlatFrontierState183] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState224, degreeTwelveModelBFlatFrontierState225, degreeTwelveModelBFlatFrontierState226, degreeTwelveModelBFlatFrontierState227] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_180_224
  · exact degreeTwelve_modelB_row11_pair_180_225
  · exact degreeTwelve_modelB_row11_pair_180_226
  · exact degreeTwelve_modelB_row11_pair_180_227
  · exact degreeTwelve_modelB_row11_pair_181_224
  · exact degreeTwelve_modelB_row11_pair_181_225
  · exact degreeTwelve_modelB_row11_pair_181_226
  · exact degreeTwelve_modelB_row11_pair_181_227
  · exact degreeTwelve_modelB_row11_pair_182_224
  · exact degreeTwelve_modelB_row11_pair_182_225
  · exact degreeTwelve_modelB_row11_pair_182_226
  · exact degreeTwelve_modelB_row11_pair_182_227
  · exact degreeTwelve_modelB_row11_pair_183_224
  · exact degreeTwelve_modelB_row11_pair_183_225
  · exact degreeTwelve_modelB_row11_pair_183_226
  · exact degreeTwelve_modelB_row11_pair_183_227

private theorem degreeTwelve_modelB_explicitUpperCell_11_14_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState180, degreeTwelveModelBFlatFrontierState181, degreeTwelveModelBFlatFrontierState182, degreeTwelveModelBFlatFrontierState183] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState228, degreeTwelveModelBFlatFrontierState229, degreeTwelveModelBFlatFrontierState230, degreeTwelveModelBFlatFrontierState231] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_180_228
  · exact degreeTwelve_modelB_row11_pair_180_229
  · exact degreeTwelve_modelB_row11_pair_180_230
  · exact degreeTwelve_modelB_row11_pair_180_231
  · exact degreeTwelve_modelB_row11_pair_181_228
  · exact degreeTwelve_modelB_row11_pair_181_229
  · exact degreeTwelve_modelB_row11_pair_181_230
  · exact degreeTwelve_modelB_row11_pair_181_231
  · exact degreeTwelve_modelB_row11_pair_182_228
  · exact degreeTwelve_modelB_row11_pair_182_229
  · exact degreeTwelve_modelB_row11_pair_182_230
  · exact degreeTwelve_modelB_row11_pair_182_231
  · exact degreeTwelve_modelB_row11_pair_183_228
  · exact degreeTwelve_modelB_row11_pair_183_229
  · exact degreeTwelve_modelB_row11_pair_183_230
  · exact degreeTwelve_modelB_row11_pair_183_231

private theorem degreeTwelve_modelB_explicitUpperCell_11_14_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_14_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_14_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState184, degreeTwelveModelBFlatFrontierState185, degreeTwelveModelBFlatFrontierState186, degreeTwelveModelBFlatFrontierState187] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState224, degreeTwelveModelBFlatFrontierState225, degreeTwelveModelBFlatFrontierState226, degreeTwelveModelBFlatFrontierState227] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_184_224
  · exact degreeTwelve_modelB_row11_pair_184_225
  · exact degreeTwelve_modelB_row11_pair_184_226
  · exact degreeTwelve_modelB_row11_pair_184_227
  · exact degreeTwelve_modelB_row11_pair_185_224
  · exact degreeTwelve_modelB_row11_pair_185_225
  · exact degreeTwelve_modelB_row11_pair_185_226
  · exact degreeTwelve_modelB_row11_pair_185_227
  · exact degreeTwelve_modelB_row11_pair_186_224
  · exact degreeTwelve_modelB_row11_pair_186_225
  · exact degreeTwelve_modelB_row11_pair_186_226
  · exact degreeTwelve_modelB_row11_pair_186_227
  · exact degreeTwelve_modelB_row11_pair_187_224
  · exact degreeTwelve_modelB_row11_pair_187_225
  · exact degreeTwelve_modelB_row11_pair_187_226
  · exact degreeTwelve_modelB_row11_pair_187_227

private theorem degreeTwelve_modelB_explicitUpperCell_11_14_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState184, degreeTwelveModelBFlatFrontierState185, degreeTwelveModelBFlatFrontierState186, degreeTwelveModelBFlatFrontierState187] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState228, degreeTwelveModelBFlatFrontierState229, degreeTwelveModelBFlatFrontierState230, degreeTwelveModelBFlatFrontierState231] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_184_228
  · exact degreeTwelve_modelB_row11_pair_184_229
  · exact degreeTwelve_modelB_row11_pair_184_230
  · exact degreeTwelve_modelB_row11_pair_184_231
  · exact degreeTwelve_modelB_row11_pair_185_228
  · exact degreeTwelve_modelB_row11_pair_185_229
  · exact degreeTwelve_modelB_row11_pair_185_230
  · exact degreeTwelve_modelB_row11_pair_185_231
  · exact degreeTwelve_modelB_row11_pair_186_228
  · exact degreeTwelve_modelB_row11_pair_186_229
  · exact degreeTwelve_modelB_row11_pair_186_230
  · exact degreeTwelve_modelB_row11_pair_186_231
  · exact degreeTwelve_modelB_row11_pair_187_228
  · exact degreeTwelve_modelB_row11_pair_187_229
  · exact degreeTwelve_modelB_row11_pair_187_230
  · exact degreeTwelve_modelB_row11_pair_187_231

private theorem degreeTwelve_modelB_explicitUpperCell_11_14_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_14_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_14_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState188, degreeTwelveModelBFlatFrontierState189, degreeTwelveModelBFlatFrontierState190, degreeTwelveModelBFlatFrontierState191] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState224, degreeTwelveModelBFlatFrontierState225, degreeTwelveModelBFlatFrontierState226, degreeTwelveModelBFlatFrontierState227] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_188_224
  · exact degreeTwelve_modelB_row11_pair_188_225
  · exact degreeTwelve_modelB_row11_pair_188_226
  · exact degreeTwelve_modelB_row11_pair_188_227
  · exact degreeTwelve_modelB_row11_pair_189_224
  · exact degreeTwelve_modelB_row11_pair_189_225
  · exact degreeTwelve_modelB_row11_pair_189_226
  · exact degreeTwelve_modelB_row11_pair_189_227
  · exact degreeTwelve_modelB_row11_pair_190_224
  · exact degreeTwelve_modelB_row11_pair_190_225
  · exact degreeTwelve_modelB_row11_pair_190_226
  · exact degreeTwelve_modelB_row11_pair_190_227
  · exact degreeTwelve_modelB_row11_pair_191_224
  · exact degreeTwelve_modelB_row11_pair_191_225
  · exact degreeTwelve_modelB_row11_pair_191_226
  · exact degreeTwelve_modelB_row11_pair_191_227

private theorem degreeTwelve_modelB_explicitUpperCell_11_14_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState188, degreeTwelveModelBFlatFrontierState189, degreeTwelveModelBFlatFrontierState190, degreeTwelveModelBFlatFrontierState191] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState228, degreeTwelveModelBFlatFrontierState229, degreeTwelveModelBFlatFrontierState230, degreeTwelveModelBFlatFrontierState231] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_188_228
  · exact degreeTwelve_modelB_row11_pair_188_229
  · exact degreeTwelve_modelB_row11_pair_188_230
  · exact degreeTwelve_modelB_row11_pair_188_231
  · exact degreeTwelve_modelB_row11_pair_189_228
  · exact degreeTwelve_modelB_row11_pair_189_229
  · exact degreeTwelve_modelB_row11_pair_189_230
  · exact degreeTwelve_modelB_row11_pair_189_231
  · exact degreeTwelve_modelB_row11_pair_190_228
  · exact degreeTwelve_modelB_row11_pair_190_229
  · exact degreeTwelve_modelB_row11_pair_190_230
  · exact degreeTwelve_modelB_row11_pair_190_231
  · exact degreeTwelve_modelB_row11_pair_191_228
  · exact degreeTwelve_modelB_row11_pair_191_229
  · exact degreeTwelve_modelB_row11_pair_191_230
  · exact degreeTwelve_modelB_row11_pair_191_231

private theorem degreeTwelve_modelB_explicitUpperCell_11_14_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_14_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4) = true := by
  decide +kernel

theorem degreeTwelve_modelB_explicitUpperCell_11_14 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock11
      degreeTwelveModelBFrontierBlock14 = true := by
  rw [degreeTwelve_modelB_frontierBlock11_eq_flat, degreeTwelve_modelB_frontierBlock14_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_11_14_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_11_14_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_11_14_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_11_14_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_11_14_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_11_14_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_11_14_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_11_14_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_11_14_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_11_14_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_11_14_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_11_14_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_11_14_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_11_14_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_11_14_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_11_14_shard_3_3

end

end Submission.Section7LowIndexSearch
