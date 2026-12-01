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

private theorem degreeTwelve_modelB_row11_pair_176_244 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState244.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState244.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState244.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_245 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState245.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState245.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState245.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_246 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState246.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState246.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState246.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_247 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState247.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState247.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState247.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_244 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState244.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState244.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState244.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_245 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState245.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState245.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState245.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_246 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState246.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState246.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState246.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_247 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState247.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState247.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState247.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_244 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState244.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState244.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState244.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_245 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState245.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState245.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState245.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_246 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState246.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState246.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState246.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_247 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState247.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState247.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState247.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_244 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState244.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState244.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState244.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_245 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState245.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState245.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState245.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_246 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState246.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState246.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState246.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_247 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState247.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState247.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState247.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![1, 0, 3, 2]) (![0, 2, 1, 1])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_248 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState248.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState248.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState248.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_249 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState249.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState249.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState249.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![0, 2, 3, 1]) (![1, 2, 0, 0])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_250 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState250.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState250.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState250.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_251 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState251.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState251.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState251.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_248 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState248.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState248.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState248.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_249 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState249.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState249.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState249.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_250 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState250.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState250.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState250.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![0, 2, 3, 1]) (![1, 2, 0, 2])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_251 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState251.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState251.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState251.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_248 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState248.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState248.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState248.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![0, 2, 3, 1]) (![1, 2, 0, 1])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_249 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState249.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState249.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState249.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_250 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState250.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState250.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState250.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_251 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState251.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState251.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState251.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_248 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState248.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState248.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState248.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_249 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState249.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState249.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState249.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_250 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState250.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState250.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState250.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_251 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState251.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState251.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState251.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_180_244 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState244.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState180.value degreeTwelveModelBFlatFrontierState244.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState244.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_180_245 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState245.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState180.value degreeTwelveModelBFlatFrontierState245.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState245.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![1, 0, 3, 2]) (![0, 2, 1, 0])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_180_246 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState246.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState180.value degreeTwelveModelBFlatFrontierState246.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState246.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_180_247 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState247.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState180.value degreeTwelveModelBFlatFrontierState247.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState247.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_181_244 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState244.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState181.value degreeTwelveModelBFlatFrontierState244.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState244.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_181_245 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState245.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState181.value degreeTwelveModelBFlatFrontierState245.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState245.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_181_246 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState246.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState181.value degreeTwelveModelBFlatFrontierState246.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState246.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![1, 0, 3, 2]) (![0, 2, 1, 2])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_181_247 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState247.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState181.value degreeTwelveModelBFlatFrontierState247.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState247.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_182_244 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState244.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState182.value degreeTwelveModelBFlatFrontierState244.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState244.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_182_245 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState245.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState182.value degreeTwelveModelBFlatFrontierState245.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState245.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_182_246 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState246.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState182.value degreeTwelveModelBFlatFrontierState246.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState246.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_182_247 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState247.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState182.value degreeTwelveModelBFlatFrontierState247.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState247.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_183_244 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState244.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState183.value degreeTwelveModelBFlatFrontierState244.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState244.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_183_245 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState245.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState183.value degreeTwelveModelBFlatFrontierState245.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState245.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_183_246 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState246.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState183.value degreeTwelveModelBFlatFrontierState246.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState246.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_183_247 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState247.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState183.value degreeTwelveModelBFlatFrontierState247.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState247.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_240 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState240.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState240.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState240.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_241 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState241.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState241.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState241.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_242 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState242.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState242.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState242.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_243 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState243.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState243.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState243.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_240 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState240.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState240.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState240.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_241 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState241.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState241.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState241.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_242 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState242.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState242.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState242.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_243 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState243.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState243.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState243.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_240 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState240.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState240.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState240.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_241 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState241.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState241.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState241.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_242 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState242.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState242.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState242.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_243 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState243.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState243.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState243.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12G
    (![2, 1, 0, 3]) (![1, 1, 0, 1])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_240 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState240.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState240.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState240.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_241 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState241.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState241.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState241.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_242 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState242.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState242.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState242.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_243 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState243.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState243.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState243.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_244 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState244.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState244.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState244.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_245 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState245.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState245.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState245.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_246 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState246.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState246.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState246.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_247 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState247.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState247.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState247.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_244 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState244.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState244.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState244.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_245 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState245.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState245.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState245.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12D
    (![3, 0, 1, 2]) (![0, 1, 1, 2])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_246 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState246.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState246.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState246.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_247 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState247.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState247.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState247.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_244 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState244.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState244.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState244.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_245 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState245.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState245.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState245.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_246 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState246.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState246.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState246.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_247 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState247.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState247.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState247.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_244 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState244.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState244.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState244.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12G
    (![2, 0, 3, 1]) (![0, 0, 2, 2])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_245 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState245.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState245.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState245.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_246 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState246.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState246.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState246.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_247 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState247.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState247.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState247.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_248 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState248.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState248.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState248.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_249 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState249.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState249.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState249.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_250 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState250.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState250.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState250.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_251 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState251.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState251.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState251.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_248 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState248.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState248.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState248.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_249 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState249.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState249.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState249.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_250 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState250.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState250.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState250.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_251 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState251.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState251.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState251.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_248 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState248.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState248.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState248.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_249 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState249.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState249.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState249.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_250 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState250.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState250.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState250.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12G
    (![2, 3, 1, 0]) (![2, 0, 1, 1])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_251 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState251.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState251.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState251.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_248 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState248.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState248.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState248.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_249 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState249.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState249.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState249.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_250 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState250.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState250.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState250.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_251 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState251.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState251.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState251.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_240 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState240.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState240.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState240.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_241 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState241.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState241.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState241.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_242 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState242.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState242.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState242.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_243 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState243.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState243.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState243.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_240 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState240.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState240.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState240.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_241 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState241.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState241.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState241.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_242 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState242.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState242.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState242.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_243 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState243.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState243.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState243.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_240 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState240.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState240.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState240.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_241 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState241.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState241.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState241.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_242 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState242.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState242.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState242.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12G
    (![2, 0, 3, 1]) (![0, 0, 2, 1])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_243 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState243.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState243.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState243.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_240 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState240.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState240.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState240.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_241 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState241.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState241.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState241.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_242 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState242.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState242.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState242.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_243 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState243.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState243.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState243.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_244 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState244.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState244.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState244.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_245 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState245.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState245.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState245.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_246 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState246.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState246.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState246.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12D
    (![3, 0, 1, 2]) (![0, 1, 1, 1])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_247 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState247.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState247.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState247.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_244 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState244.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState244.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState244.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12G
    (![2, 1, 0, 3]) (![1, 1, 0, 0])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_245 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState245.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState245.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState245.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_246 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState246.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState246.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState246.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_247 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState247.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState247.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState247.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_244 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState244.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState244.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState244.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_245 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState245.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState245.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState245.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_246 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState246.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState246.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState246.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_247 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState247.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState247.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState247.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_244 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState244.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState244.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState244.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_245 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState245.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState245.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState245.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_246 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState246.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState246.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState246.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_247 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState247.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState247.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState247.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12D
    (![3, 0, 1, 2]) (![0, 1, 1, 0])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_248 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState248.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState248.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState248.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_249 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState249.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState249.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState249.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_250 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState250.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState250.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState250.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_251 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState251.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState251.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState251.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_248 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState248.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState248.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState248.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12G
    (![2, 3, 1, 0]) (![2, 0, 1, 0])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_249 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState249.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState249.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState249.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_250 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState250.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState250.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState250.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_251 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState251.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState251.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState251.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_248 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState248.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState248.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState248.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_249 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState249.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState249.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState249.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_250 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState250.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState250.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState250.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_251 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState251.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState251.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState251.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_248 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState248.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState248.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState248.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_249 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState249.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState249.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState249.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_250 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState250.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState250.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState250.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_251 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState251.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState251.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState251.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_15_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock15.take 8).take 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_15_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock15.take 8).drop 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState176, degreeTwelveModelBFlatFrontierState177, degreeTwelveModelBFlatFrontierState178, degreeTwelveModelBFlatFrontierState179] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState244, degreeTwelveModelBFlatFrontierState245, degreeTwelveModelBFlatFrontierState246, degreeTwelveModelBFlatFrontierState247] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_176_244
  · exact degreeTwelve_modelB_row11_pair_176_245
  · exact degreeTwelve_modelB_row11_pair_176_246
  · exact degreeTwelve_modelB_row11_pair_176_247
  · exact degreeTwelve_modelB_row11_pair_177_244
  · exact degreeTwelve_modelB_row11_pair_177_245
  · exact degreeTwelve_modelB_row11_pair_177_246
  · exact degreeTwelve_modelB_row11_pair_177_247
  · exact degreeTwelve_modelB_row11_pair_178_244
  · exact degreeTwelve_modelB_row11_pair_178_245
  · exact degreeTwelve_modelB_row11_pair_178_246
  · exact degreeTwelve_modelB_row11_pair_178_247
  · exact degreeTwelve_modelB_row11_pair_179_244
  · exact degreeTwelve_modelB_row11_pair_179_245
  · exact degreeTwelve_modelB_row11_pair_179_246
  · exact degreeTwelve_modelB_row11_pair_179_247

private theorem degreeTwelve_modelB_explicitUpperCell_11_15_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock15.drop 8).take 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState176, degreeTwelveModelBFlatFrontierState177, degreeTwelveModelBFlatFrontierState178, degreeTwelveModelBFlatFrontierState179] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState248, degreeTwelveModelBFlatFrontierState249, degreeTwelveModelBFlatFrontierState250, degreeTwelveModelBFlatFrontierState251] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_176_248
  · exact degreeTwelve_modelB_row11_pair_176_249
  · exact degreeTwelve_modelB_row11_pair_176_250
  · exact degreeTwelve_modelB_row11_pair_176_251
  · exact degreeTwelve_modelB_row11_pair_177_248
  · exact degreeTwelve_modelB_row11_pair_177_249
  · exact degreeTwelve_modelB_row11_pair_177_250
  · exact degreeTwelve_modelB_row11_pair_177_251
  · exact degreeTwelve_modelB_row11_pair_178_248
  · exact degreeTwelve_modelB_row11_pair_178_249
  · exact degreeTwelve_modelB_row11_pair_178_250
  · exact degreeTwelve_modelB_row11_pair_178_251
  · exact degreeTwelve_modelB_row11_pair_179_248
  · exact degreeTwelve_modelB_row11_pair_179_249
  · exact degreeTwelve_modelB_row11_pair_179_250
  · exact degreeTwelve_modelB_row11_pair_179_251

private theorem degreeTwelve_modelB_explicitUpperCell_11_15_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock15.drop 8).drop 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_15_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock15.take 8).take 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_15_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock15.take 8).drop 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState180, degreeTwelveModelBFlatFrontierState181, degreeTwelveModelBFlatFrontierState182, degreeTwelveModelBFlatFrontierState183] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState244, degreeTwelveModelBFlatFrontierState245, degreeTwelveModelBFlatFrontierState246, degreeTwelveModelBFlatFrontierState247] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_180_244
  · exact degreeTwelve_modelB_row11_pair_180_245
  · exact degreeTwelve_modelB_row11_pair_180_246
  · exact degreeTwelve_modelB_row11_pair_180_247
  · exact degreeTwelve_modelB_row11_pair_181_244
  · exact degreeTwelve_modelB_row11_pair_181_245
  · exact degreeTwelve_modelB_row11_pair_181_246
  · exact degreeTwelve_modelB_row11_pair_181_247
  · exact degreeTwelve_modelB_row11_pair_182_244
  · exact degreeTwelve_modelB_row11_pair_182_245
  · exact degreeTwelve_modelB_row11_pair_182_246
  · exact degreeTwelve_modelB_row11_pair_182_247
  · exact degreeTwelve_modelB_row11_pair_183_244
  · exact degreeTwelve_modelB_row11_pair_183_245
  · exact degreeTwelve_modelB_row11_pair_183_246
  · exact degreeTwelve_modelB_row11_pair_183_247

private theorem degreeTwelve_modelB_explicitUpperCell_11_15_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock15.drop 8).take 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_15_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock15.drop 8).drop 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_15_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock15.take 8).take 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState184, degreeTwelveModelBFlatFrontierState185, degreeTwelveModelBFlatFrontierState186, degreeTwelveModelBFlatFrontierState187] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState240, degreeTwelveModelBFlatFrontierState241, degreeTwelveModelBFlatFrontierState242, degreeTwelveModelBFlatFrontierState243] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_184_240
  · exact degreeTwelve_modelB_row11_pair_184_241
  · exact degreeTwelve_modelB_row11_pair_184_242
  · exact degreeTwelve_modelB_row11_pair_184_243
  · exact degreeTwelve_modelB_row11_pair_185_240
  · exact degreeTwelve_modelB_row11_pair_185_241
  · exact degreeTwelve_modelB_row11_pair_185_242
  · exact degreeTwelve_modelB_row11_pair_185_243
  · exact degreeTwelve_modelB_row11_pair_186_240
  · exact degreeTwelve_modelB_row11_pair_186_241
  · exact degreeTwelve_modelB_row11_pair_186_242
  · exact degreeTwelve_modelB_row11_pair_186_243
  · exact degreeTwelve_modelB_row11_pair_187_240
  · exact degreeTwelve_modelB_row11_pair_187_241
  · exact degreeTwelve_modelB_row11_pair_187_242
  · exact degreeTwelve_modelB_row11_pair_187_243

private theorem degreeTwelve_modelB_explicitUpperCell_11_15_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock15.take 8).drop 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState184, degreeTwelveModelBFlatFrontierState185, degreeTwelveModelBFlatFrontierState186, degreeTwelveModelBFlatFrontierState187] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState244, degreeTwelveModelBFlatFrontierState245, degreeTwelveModelBFlatFrontierState246, degreeTwelveModelBFlatFrontierState247] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_184_244
  · exact degreeTwelve_modelB_row11_pair_184_245
  · exact degreeTwelve_modelB_row11_pair_184_246
  · exact degreeTwelve_modelB_row11_pair_184_247
  · exact degreeTwelve_modelB_row11_pair_185_244
  · exact degreeTwelve_modelB_row11_pair_185_245
  · exact degreeTwelve_modelB_row11_pair_185_246
  · exact degreeTwelve_modelB_row11_pair_185_247
  · exact degreeTwelve_modelB_row11_pair_186_244
  · exact degreeTwelve_modelB_row11_pair_186_245
  · exact degreeTwelve_modelB_row11_pair_186_246
  · exact degreeTwelve_modelB_row11_pair_186_247
  · exact degreeTwelve_modelB_row11_pair_187_244
  · exact degreeTwelve_modelB_row11_pair_187_245
  · exact degreeTwelve_modelB_row11_pair_187_246
  · exact degreeTwelve_modelB_row11_pair_187_247

private theorem degreeTwelve_modelB_explicitUpperCell_11_15_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock15.drop 8).take 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState184, degreeTwelveModelBFlatFrontierState185, degreeTwelveModelBFlatFrontierState186, degreeTwelveModelBFlatFrontierState187] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState248, degreeTwelveModelBFlatFrontierState249, degreeTwelveModelBFlatFrontierState250, degreeTwelveModelBFlatFrontierState251] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_184_248
  · exact degreeTwelve_modelB_row11_pair_184_249
  · exact degreeTwelve_modelB_row11_pair_184_250
  · exact degreeTwelve_modelB_row11_pair_184_251
  · exact degreeTwelve_modelB_row11_pair_185_248
  · exact degreeTwelve_modelB_row11_pair_185_249
  · exact degreeTwelve_modelB_row11_pair_185_250
  · exact degreeTwelve_modelB_row11_pair_185_251
  · exact degreeTwelve_modelB_row11_pair_186_248
  · exact degreeTwelve_modelB_row11_pair_186_249
  · exact degreeTwelve_modelB_row11_pair_186_250
  · exact degreeTwelve_modelB_row11_pair_186_251
  · exact degreeTwelve_modelB_row11_pair_187_248
  · exact degreeTwelve_modelB_row11_pair_187_249
  · exact degreeTwelve_modelB_row11_pair_187_250
  · exact degreeTwelve_modelB_row11_pair_187_251

private theorem degreeTwelve_modelB_explicitUpperCell_11_15_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock15.drop 8).drop 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_15_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock15.take 8).take 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState188, degreeTwelveModelBFlatFrontierState189, degreeTwelveModelBFlatFrontierState190, degreeTwelveModelBFlatFrontierState191] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState240, degreeTwelveModelBFlatFrontierState241, degreeTwelveModelBFlatFrontierState242, degreeTwelveModelBFlatFrontierState243] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_188_240
  · exact degreeTwelve_modelB_row11_pair_188_241
  · exact degreeTwelve_modelB_row11_pair_188_242
  · exact degreeTwelve_modelB_row11_pair_188_243
  · exact degreeTwelve_modelB_row11_pair_189_240
  · exact degreeTwelve_modelB_row11_pair_189_241
  · exact degreeTwelve_modelB_row11_pair_189_242
  · exact degreeTwelve_modelB_row11_pair_189_243
  · exact degreeTwelve_modelB_row11_pair_190_240
  · exact degreeTwelve_modelB_row11_pair_190_241
  · exact degreeTwelve_modelB_row11_pair_190_242
  · exact degreeTwelve_modelB_row11_pair_190_243
  · exact degreeTwelve_modelB_row11_pair_191_240
  · exact degreeTwelve_modelB_row11_pair_191_241
  · exact degreeTwelve_modelB_row11_pair_191_242
  · exact degreeTwelve_modelB_row11_pair_191_243

private theorem degreeTwelve_modelB_explicitUpperCell_11_15_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock15.take 8).drop 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState188, degreeTwelveModelBFlatFrontierState189, degreeTwelveModelBFlatFrontierState190, degreeTwelveModelBFlatFrontierState191] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState244, degreeTwelveModelBFlatFrontierState245, degreeTwelveModelBFlatFrontierState246, degreeTwelveModelBFlatFrontierState247] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_188_244
  · exact degreeTwelve_modelB_row11_pair_188_245
  · exact degreeTwelve_modelB_row11_pair_188_246
  · exact degreeTwelve_modelB_row11_pair_188_247
  · exact degreeTwelve_modelB_row11_pair_189_244
  · exact degreeTwelve_modelB_row11_pair_189_245
  · exact degreeTwelve_modelB_row11_pair_189_246
  · exact degreeTwelve_modelB_row11_pair_189_247
  · exact degreeTwelve_modelB_row11_pair_190_244
  · exact degreeTwelve_modelB_row11_pair_190_245
  · exact degreeTwelve_modelB_row11_pair_190_246
  · exact degreeTwelve_modelB_row11_pair_190_247
  · exact degreeTwelve_modelB_row11_pair_191_244
  · exact degreeTwelve_modelB_row11_pair_191_245
  · exact degreeTwelve_modelB_row11_pair_191_246
  · exact degreeTwelve_modelB_row11_pair_191_247

private theorem degreeTwelve_modelB_explicitUpperCell_11_15_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock15.drop 8).take 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState188, degreeTwelveModelBFlatFrontierState189, degreeTwelveModelBFlatFrontierState190, degreeTwelveModelBFlatFrontierState191] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState248, degreeTwelveModelBFlatFrontierState249, degreeTwelveModelBFlatFrontierState250, degreeTwelveModelBFlatFrontierState251] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_188_248
  · exact degreeTwelve_modelB_row11_pair_188_249
  · exact degreeTwelve_modelB_row11_pair_188_250
  · exact degreeTwelve_modelB_row11_pair_188_251
  · exact degreeTwelve_modelB_row11_pair_189_248
  · exact degreeTwelve_modelB_row11_pair_189_249
  · exact degreeTwelve_modelB_row11_pair_189_250
  · exact degreeTwelve_modelB_row11_pair_189_251
  · exact degreeTwelve_modelB_row11_pair_190_248
  · exact degreeTwelve_modelB_row11_pair_190_249
  · exact degreeTwelve_modelB_row11_pair_190_250
  · exact degreeTwelve_modelB_row11_pair_190_251
  · exact degreeTwelve_modelB_row11_pair_191_248
  · exact degreeTwelve_modelB_row11_pair_191_249
  · exact degreeTwelve_modelB_row11_pair_191_250
  · exact degreeTwelve_modelB_row11_pair_191_251

private theorem degreeTwelve_modelB_explicitUpperCell_11_15_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock15.drop 8).drop 4) = true := by
  decide +kernel

theorem degreeTwelve_modelB_explicitUpperCell_11_15 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock11
      degreeTwelveModelBFrontierBlock15 = true := by
  rw [degreeTwelve_modelB_frontierBlock11_eq_flat, degreeTwelve_modelB_frontierBlock15_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_11_15_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_11_15_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_11_15_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_11_15_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_11_15_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_11_15_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_11_15_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_11_15_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_11_15_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_11_15_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_11_15_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_11_15_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_11_15_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_11_15_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_11_15_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_11_15_shard_3_3

end

end Submission.Section7LowIndexSearch
