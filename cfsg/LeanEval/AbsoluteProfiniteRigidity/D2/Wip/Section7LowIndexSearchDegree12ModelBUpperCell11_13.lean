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

private theorem degreeTwelve_modelB_row11_pair_176_212 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState212.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState212.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState212.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_213 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState213.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState213.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState213.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_214 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState214.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState214.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState214.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12D
    (![0, 3, 1, 2]) (![2, 2, 0, 0])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_215 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState215.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState215.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState215.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_212 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState212.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState212.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState212.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_213 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState213.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState213.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState213.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_214 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState214.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState214.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState214.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_215 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState215.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState215.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState215.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12D
    (![0, 3, 1, 2]) (![2, 2, 0, 2])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_212 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState212.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState212.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState212.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_213 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState213.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState213.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState213.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_214 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState214.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState214.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState214.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_215 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState215.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState215.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState215.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_212 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState212.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState212.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState212.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_213 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState213.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState213.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState213.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_214 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState214.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState214.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState214.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_215 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState215.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState215.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState215.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_216 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState216.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState216.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState216.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_217 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState217.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState217.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState217.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_218 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState218.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState218.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState218.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_176_219 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState219.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState176.value degreeTwelveModelBFlatFrontierState219.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState176.value, degreeTwelveModelBFlatFrontierState219.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_216 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState216.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState216.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState216.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_217 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState217.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState217.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState217.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_218 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState218.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState218.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState218.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_177_219 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState219.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState177.value degreeTwelveModelBFlatFrontierState219.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState177.value, degreeTwelveModelBFlatFrontierState219.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_216 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState216.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState216.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState216.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12D
    (![0, 3, 1, 2]) (![2, 2, 0, 1])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_217 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState217.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState217.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState217.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_218 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState218.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState218.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState218.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_178_219 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState219.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState178.value degreeTwelveModelBFlatFrontierState219.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState178.value, degreeTwelveModelBFlatFrontierState219.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_216 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState216.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState216.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState216.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_217 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState217.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState217.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState217.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12D
    (![0, 3, 1, 2]) (![2, 2, 2, 0])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_218 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState218.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState218.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState218.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_179_219 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState219.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState179.value degreeTwelveModelBFlatFrontierState219.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState179.value, degreeTwelveModelBFlatFrontierState219.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_180_216 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState216.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState180.value degreeTwelveModelBFlatFrontierState216.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState216.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_180_217 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState217.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState180.value degreeTwelveModelBFlatFrontierState217.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState217.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_180_218 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState218.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState180.value degreeTwelveModelBFlatFrontierState218.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState218.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12D
    (![0, 3, 1, 2]) (![2, 2, 2, 2])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_180_219 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState219.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState180.value degreeTwelveModelBFlatFrontierState219.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState219.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_181_216 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState216.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState181.value degreeTwelveModelBFlatFrontierState216.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState216.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_181_217 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState217.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState181.value degreeTwelveModelBFlatFrontierState217.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState217.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_181_218 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState218.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState181.value degreeTwelveModelBFlatFrontierState218.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState218.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_181_219 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState219.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState181.value degreeTwelveModelBFlatFrontierState219.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState219.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12D
    (![0, 3, 1, 2]) (![2, 2, 2, 1])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_182_216 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState216.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState182.value degreeTwelveModelBFlatFrontierState216.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState216.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_182_217 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState217.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState182.value degreeTwelveModelBFlatFrontierState217.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState217.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_182_218 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState218.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState182.value degreeTwelveModelBFlatFrontierState218.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState218.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_182_219 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState219.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState182.value degreeTwelveModelBFlatFrontierState219.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState219.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_183_216 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState216.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState183.value degreeTwelveModelBFlatFrontierState216.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState216.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_183_217 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState217.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState183.value degreeTwelveModelBFlatFrontierState217.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState217.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_183_218 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState218.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState183.value degreeTwelveModelBFlatFrontierState218.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState218.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_183_219 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState219.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState183.value degreeTwelveModelBFlatFrontierState219.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState219.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_180_220 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState220.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState180.value degreeTwelveModelBFlatFrontierState220.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState220.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_180_221 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState221.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState180.value degreeTwelveModelBFlatFrontierState221.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState221.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_180_222 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState222.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState180.value degreeTwelveModelBFlatFrontierState222.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState222.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_180_223 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState223.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState180.value degreeTwelveModelBFlatFrontierState223.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState180.value, degreeTwelveModelBFlatFrontierState223.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_181_220 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState220.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState181.value degreeTwelveModelBFlatFrontierState220.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState220.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_181_221 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState221.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState181.value degreeTwelveModelBFlatFrontierState221.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState221.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_181_222 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState222.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState181.value degreeTwelveModelBFlatFrontierState222.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState222.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_181_223 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState223.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState181.value degreeTwelveModelBFlatFrontierState223.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState181.value, degreeTwelveModelBFlatFrontierState223.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_182_220 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState220.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState182.value degreeTwelveModelBFlatFrontierState220.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState220.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12D
    (![0, 3, 1, 2]) (![2, 2, 1, 0])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_182_221 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState221.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState182.value degreeTwelveModelBFlatFrontierState221.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState221.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_182_222 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState222.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState182.value degreeTwelveModelBFlatFrontierState222.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState222.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_182_223 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState223.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState182.value degreeTwelveModelBFlatFrontierState223.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState182.value, degreeTwelveModelBFlatFrontierState223.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![0, 1, 2, 3]) (![0, 2, 1, 0])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_183_220 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState220.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState183.value degreeTwelveModelBFlatFrontierState220.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState220.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_183_221 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState221.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState183.value degreeTwelveModelBFlatFrontierState221.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState221.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12D
    (![0, 3, 1, 2]) (![2, 2, 1, 2])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_183_222 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState222.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState183.value degreeTwelveModelBFlatFrontierState222.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState222.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_183_223 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState223.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState183.value degreeTwelveModelBFlatFrontierState223.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState183.value, degreeTwelveModelBFlatFrontierState223.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_212 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState212.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState212.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState212.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_213 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState213.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState213.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState213.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_214 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState214.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState214.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState214.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_215 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState215.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState215.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState215.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_212 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState212.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState212.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState212.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_213 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState213.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState213.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState213.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_214 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState214.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState214.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState214.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_215 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState215.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState215.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState215.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![0, 1, 3, 2]) (![0, 2, 0, 0])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_212 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState212.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState212.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState212.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_213 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState213.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState213.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState213.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_214 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState214.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState214.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState214.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_215 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState215.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState215.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState215.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_212 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState212.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState212.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState212.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_213 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState213.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState213.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState213.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_214 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState214.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState214.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState214.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_215 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState215.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState215.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState215.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_216 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState216.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState216.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState216.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_217 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState217.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState217.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState217.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_218 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState218.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState218.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState218.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_219 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState219.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState219.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState219.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_216 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState216.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState216.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState216.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_217 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState217.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState217.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState217.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_218 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState218.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState218.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState218.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_219 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState219.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState219.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState219.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_216 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState216.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState216.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState216.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_217 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState217.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState217.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState217.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_218 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState218.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState218.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState218.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![0, 1, 3, 2]) (![0, 2, 2, 0])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_219 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState219.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState219.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState219.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_216 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState216.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState216.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState216.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_217 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState217.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState217.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState217.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_218 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState218.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState218.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState218.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_219 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState219.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState219.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState219.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_220 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState220.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState220.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState220.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_221 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState221.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState221.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState221.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_222 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState222.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState222.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState222.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12D
    (![0, 3, 1, 2]) (![2, 2, 1, 1])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_223 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState223.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState223.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState223.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_220 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState220.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState220.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState220.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_221 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState221.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState221.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState221.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_222 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState222.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState222.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState222.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_223 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState223.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState223.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState223.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12D
    (![0, 3, 2, 1]) (![2, 2, 0, 0])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_220 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState220.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState220.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState220.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_221 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState221.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState221.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState221.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_222 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState222.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState222.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState222.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_223 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState223.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState223.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState223.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_220 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState220.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState220.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState220.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_221 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState221.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState221.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState221.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![0, 1, 3, 2]) (![0, 2, 1, 0])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_222 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState222.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState222.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState222.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_223 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState223.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState223.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState223.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_212 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState212.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState212.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState212.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_213 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState213.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState213.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState213.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_214 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState214.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState214.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState214.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_215 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState215.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState215.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState215.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_212 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState212.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState212.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState212.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_213 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState213.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState213.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState213.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_214 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState214.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState214.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState214.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_215 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState215.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState215.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState215.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_212 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState212.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState212.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState212.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_213 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState213.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState213.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState213.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_214 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState214.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState214.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState214.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_215 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState215.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState215.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState215.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_212 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState212.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState212.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState212.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_213 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState213.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState213.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState213.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_214 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState214.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState214.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState214.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![0, 1, 3, 2]) (![0, 2, 0, 1])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_215 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState215.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState215.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState215.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_216 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState216.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState216.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState216.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![0, 1, 3, 2]) (![0, 2, 0, 2])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_217 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState217.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState217.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState217.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_218 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState218.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState218.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState218.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_219 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState219.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState219.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState219.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_216 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState216.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState216.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState216.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_217 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState217.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState217.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState217.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_218 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState218.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState218.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState218.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_219 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState219.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState219.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState219.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![0, 1, 3, 2]) (![0, 2, 2, 2])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_216 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState216.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState216.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState216.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_217 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState217.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState217.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState217.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_218 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState218.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState218.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState218.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_219 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState219.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState219.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState219.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_216 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState216.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState216.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState216.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_217 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState217.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState217.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState217.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_218 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState218.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState218.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState218.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_219 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState219.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState219.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState219.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_220 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState220.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState220.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState220.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_221 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState221.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState221.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState221.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_222 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState222.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState222.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState222.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_223 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState223.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState223.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState223.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_220 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState220.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState220.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState220.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_221 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState221.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState221.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState221.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_222 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState222.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState222.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState222.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_223 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState223.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState223.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState223.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_220 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState220.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState220.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState220.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_221 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState221.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState221.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState221.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_222 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState222.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState222.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState222.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12F
    (![0, 1, 3, 2]) (![0, 2, 1, 2])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_223 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState223.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState223.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState223.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_220 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState220.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState220.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState220.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_221 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState221.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState221.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState221.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_222 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState222.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState222.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState222.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_223 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState223.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState223.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState223.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_13_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock13.take 8).take 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_13_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock13.take 8).drop 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState176, degreeTwelveModelBFlatFrontierState177, degreeTwelveModelBFlatFrontierState178, degreeTwelveModelBFlatFrontierState179] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState212, degreeTwelveModelBFlatFrontierState213, degreeTwelveModelBFlatFrontierState214, degreeTwelveModelBFlatFrontierState215] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_176_212
  · exact degreeTwelve_modelB_row11_pair_176_213
  · exact degreeTwelve_modelB_row11_pair_176_214
  · exact degreeTwelve_modelB_row11_pair_176_215
  · exact degreeTwelve_modelB_row11_pair_177_212
  · exact degreeTwelve_modelB_row11_pair_177_213
  · exact degreeTwelve_modelB_row11_pair_177_214
  · exact degreeTwelve_modelB_row11_pair_177_215
  · exact degreeTwelve_modelB_row11_pair_178_212
  · exact degreeTwelve_modelB_row11_pair_178_213
  · exact degreeTwelve_modelB_row11_pair_178_214
  · exact degreeTwelve_modelB_row11_pair_178_215
  · exact degreeTwelve_modelB_row11_pair_179_212
  · exact degreeTwelve_modelB_row11_pair_179_213
  · exact degreeTwelve_modelB_row11_pair_179_214
  · exact degreeTwelve_modelB_row11_pair_179_215

private theorem degreeTwelve_modelB_explicitUpperCell_11_13_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock13.drop 8).take 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState176, degreeTwelveModelBFlatFrontierState177, degreeTwelveModelBFlatFrontierState178, degreeTwelveModelBFlatFrontierState179] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState216, degreeTwelveModelBFlatFrontierState217, degreeTwelveModelBFlatFrontierState218, degreeTwelveModelBFlatFrontierState219] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_176_216
  · exact degreeTwelve_modelB_row11_pair_176_217
  · exact degreeTwelve_modelB_row11_pair_176_218
  · exact degreeTwelve_modelB_row11_pair_176_219
  · exact degreeTwelve_modelB_row11_pair_177_216
  · exact degreeTwelve_modelB_row11_pair_177_217
  · exact degreeTwelve_modelB_row11_pair_177_218
  · exact degreeTwelve_modelB_row11_pair_177_219
  · exact degreeTwelve_modelB_row11_pair_178_216
  · exact degreeTwelve_modelB_row11_pair_178_217
  · exact degreeTwelve_modelB_row11_pair_178_218
  · exact degreeTwelve_modelB_row11_pair_178_219
  · exact degreeTwelve_modelB_row11_pair_179_216
  · exact degreeTwelve_modelB_row11_pair_179_217
  · exact degreeTwelve_modelB_row11_pair_179_218
  · exact degreeTwelve_modelB_row11_pair_179_219

private theorem degreeTwelve_modelB_explicitUpperCell_11_13_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock13.drop 8).drop 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_13_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock13.take 8).take 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_13_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock13.take 8).drop 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_13_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock13.drop 8).take 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState180, degreeTwelveModelBFlatFrontierState181, degreeTwelveModelBFlatFrontierState182, degreeTwelveModelBFlatFrontierState183] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState216, degreeTwelveModelBFlatFrontierState217, degreeTwelveModelBFlatFrontierState218, degreeTwelveModelBFlatFrontierState219] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_180_216
  · exact degreeTwelve_modelB_row11_pair_180_217
  · exact degreeTwelve_modelB_row11_pair_180_218
  · exact degreeTwelve_modelB_row11_pair_180_219
  · exact degreeTwelve_modelB_row11_pair_181_216
  · exact degreeTwelve_modelB_row11_pair_181_217
  · exact degreeTwelve_modelB_row11_pair_181_218
  · exact degreeTwelve_modelB_row11_pair_181_219
  · exact degreeTwelve_modelB_row11_pair_182_216
  · exact degreeTwelve_modelB_row11_pair_182_217
  · exact degreeTwelve_modelB_row11_pair_182_218
  · exact degreeTwelve_modelB_row11_pair_182_219
  · exact degreeTwelve_modelB_row11_pair_183_216
  · exact degreeTwelve_modelB_row11_pair_183_217
  · exact degreeTwelve_modelB_row11_pair_183_218
  · exact degreeTwelve_modelB_row11_pair_183_219

private theorem degreeTwelve_modelB_explicitUpperCell_11_13_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock13.drop 8).drop 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState180, degreeTwelveModelBFlatFrontierState181, degreeTwelveModelBFlatFrontierState182, degreeTwelveModelBFlatFrontierState183] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState220, degreeTwelveModelBFlatFrontierState221, degreeTwelveModelBFlatFrontierState222, degreeTwelveModelBFlatFrontierState223] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_180_220
  · exact degreeTwelve_modelB_row11_pair_180_221
  · exact degreeTwelve_modelB_row11_pair_180_222
  · exact degreeTwelve_modelB_row11_pair_180_223
  · exact degreeTwelve_modelB_row11_pair_181_220
  · exact degreeTwelve_modelB_row11_pair_181_221
  · exact degreeTwelve_modelB_row11_pair_181_222
  · exact degreeTwelve_modelB_row11_pair_181_223
  · exact degreeTwelve_modelB_row11_pair_182_220
  · exact degreeTwelve_modelB_row11_pair_182_221
  · exact degreeTwelve_modelB_row11_pair_182_222
  · exact degreeTwelve_modelB_row11_pair_182_223
  · exact degreeTwelve_modelB_row11_pair_183_220
  · exact degreeTwelve_modelB_row11_pair_183_221
  · exact degreeTwelve_modelB_row11_pair_183_222
  · exact degreeTwelve_modelB_row11_pair_183_223

private theorem degreeTwelve_modelB_explicitUpperCell_11_13_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock13.take 8).take 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_13_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock13.take 8).drop 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState184, degreeTwelveModelBFlatFrontierState185, degreeTwelveModelBFlatFrontierState186, degreeTwelveModelBFlatFrontierState187] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState212, degreeTwelveModelBFlatFrontierState213, degreeTwelveModelBFlatFrontierState214, degreeTwelveModelBFlatFrontierState215] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_184_212
  · exact degreeTwelve_modelB_row11_pair_184_213
  · exact degreeTwelve_modelB_row11_pair_184_214
  · exact degreeTwelve_modelB_row11_pair_184_215
  · exact degreeTwelve_modelB_row11_pair_185_212
  · exact degreeTwelve_modelB_row11_pair_185_213
  · exact degreeTwelve_modelB_row11_pair_185_214
  · exact degreeTwelve_modelB_row11_pair_185_215
  · exact degreeTwelve_modelB_row11_pair_186_212
  · exact degreeTwelve_modelB_row11_pair_186_213
  · exact degreeTwelve_modelB_row11_pair_186_214
  · exact degreeTwelve_modelB_row11_pair_186_215
  · exact degreeTwelve_modelB_row11_pair_187_212
  · exact degreeTwelve_modelB_row11_pair_187_213
  · exact degreeTwelve_modelB_row11_pair_187_214
  · exact degreeTwelve_modelB_row11_pair_187_215

private theorem degreeTwelve_modelB_explicitUpperCell_11_13_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock13.drop 8).take 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState184, degreeTwelveModelBFlatFrontierState185, degreeTwelveModelBFlatFrontierState186, degreeTwelveModelBFlatFrontierState187] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState216, degreeTwelveModelBFlatFrontierState217, degreeTwelveModelBFlatFrontierState218, degreeTwelveModelBFlatFrontierState219] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_184_216
  · exact degreeTwelve_modelB_row11_pair_184_217
  · exact degreeTwelve_modelB_row11_pair_184_218
  · exact degreeTwelve_modelB_row11_pair_184_219
  · exact degreeTwelve_modelB_row11_pair_185_216
  · exact degreeTwelve_modelB_row11_pair_185_217
  · exact degreeTwelve_modelB_row11_pair_185_218
  · exact degreeTwelve_modelB_row11_pair_185_219
  · exact degreeTwelve_modelB_row11_pair_186_216
  · exact degreeTwelve_modelB_row11_pair_186_217
  · exact degreeTwelve_modelB_row11_pair_186_218
  · exact degreeTwelve_modelB_row11_pair_186_219
  · exact degreeTwelve_modelB_row11_pair_187_216
  · exact degreeTwelve_modelB_row11_pair_187_217
  · exact degreeTwelve_modelB_row11_pair_187_218
  · exact degreeTwelve_modelB_row11_pair_187_219

private theorem degreeTwelve_modelB_explicitUpperCell_11_13_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock13.drop 8).drop 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState184, degreeTwelveModelBFlatFrontierState185, degreeTwelveModelBFlatFrontierState186, degreeTwelveModelBFlatFrontierState187] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState220, degreeTwelveModelBFlatFrontierState221, degreeTwelveModelBFlatFrontierState222, degreeTwelveModelBFlatFrontierState223] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_184_220
  · exact degreeTwelve_modelB_row11_pair_184_221
  · exact degreeTwelve_modelB_row11_pair_184_222
  · exact degreeTwelve_modelB_row11_pair_184_223
  · exact degreeTwelve_modelB_row11_pair_185_220
  · exact degreeTwelve_modelB_row11_pair_185_221
  · exact degreeTwelve_modelB_row11_pair_185_222
  · exact degreeTwelve_modelB_row11_pair_185_223
  · exact degreeTwelve_modelB_row11_pair_186_220
  · exact degreeTwelve_modelB_row11_pair_186_221
  · exact degreeTwelve_modelB_row11_pair_186_222
  · exact degreeTwelve_modelB_row11_pair_186_223
  · exact degreeTwelve_modelB_row11_pair_187_220
  · exact degreeTwelve_modelB_row11_pair_187_221
  · exact degreeTwelve_modelB_row11_pair_187_222
  · exact degreeTwelve_modelB_row11_pair_187_223

private theorem degreeTwelve_modelB_explicitUpperCell_11_13_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock13.take 8).take 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_13_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock13.take 8).drop 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState188, degreeTwelveModelBFlatFrontierState189, degreeTwelveModelBFlatFrontierState190, degreeTwelveModelBFlatFrontierState191] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState212, degreeTwelveModelBFlatFrontierState213, degreeTwelveModelBFlatFrontierState214, degreeTwelveModelBFlatFrontierState215] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_188_212
  · exact degreeTwelve_modelB_row11_pair_188_213
  · exact degreeTwelve_modelB_row11_pair_188_214
  · exact degreeTwelve_modelB_row11_pair_188_215
  · exact degreeTwelve_modelB_row11_pair_189_212
  · exact degreeTwelve_modelB_row11_pair_189_213
  · exact degreeTwelve_modelB_row11_pair_189_214
  · exact degreeTwelve_modelB_row11_pair_189_215
  · exact degreeTwelve_modelB_row11_pair_190_212
  · exact degreeTwelve_modelB_row11_pair_190_213
  · exact degreeTwelve_modelB_row11_pair_190_214
  · exact degreeTwelve_modelB_row11_pair_190_215
  · exact degreeTwelve_modelB_row11_pair_191_212
  · exact degreeTwelve_modelB_row11_pair_191_213
  · exact degreeTwelve_modelB_row11_pair_191_214
  · exact degreeTwelve_modelB_row11_pair_191_215

private theorem degreeTwelve_modelB_explicitUpperCell_11_13_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock13.drop 8).take 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState188, degreeTwelveModelBFlatFrontierState189, degreeTwelveModelBFlatFrontierState190, degreeTwelveModelBFlatFrontierState191] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState216, degreeTwelveModelBFlatFrontierState217, degreeTwelveModelBFlatFrontierState218, degreeTwelveModelBFlatFrontierState219] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_188_216
  · exact degreeTwelve_modelB_row11_pair_188_217
  · exact degreeTwelve_modelB_row11_pair_188_218
  · exact degreeTwelve_modelB_row11_pair_188_219
  · exact degreeTwelve_modelB_row11_pair_189_216
  · exact degreeTwelve_modelB_row11_pair_189_217
  · exact degreeTwelve_modelB_row11_pair_189_218
  · exact degreeTwelve_modelB_row11_pair_189_219
  · exact degreeTwelve_modelB_row11_pair_190_216
  · exact degreeTwelve_modelB_row11_pair_190_217
  · exact degreeTwelve_modelB_row11_pair_190_218
  · exact degreeTwelve_modelB_row11_pair_190_219
  · exact degreeTwelve_modelB_row11_pair_191_216
  · exact degreeTwelve_modelB_row11_pair_191_217
  · exact degreeTwelve_modelB_row11_pair_191_218
  · exact degreeTwelve_modelB_row11_pair_191_219

private theorem degreeTwelve_modelB_explicitUpperCell_11_13_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock13.drop 8).drop 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState188, degreeTwelveModelBFlatFrontierState189, degreeTwelveModelBFlatFrontierState190, degreeTwelveModelBFlatFrontierState191] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState220, degreeTwelveModelBFlatFrontierState221, degreeTwelveModelBFlatFrontierState222, degreeTwelveModelBFlatFrontierState223] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_188_220
  · exact degreeTwelve_modelB_row11_pair_188_221
  · exact degreeTwelve_modelB_row11_pair_188_222
  · exact degreeTwelve_modelB_row11_pair_188_223
  · exact degreeTwelve_modelB_row11_pair_189_220
  · exact degreeTwelve_modelB_row11_pair_189_221
  · exact degreeTwelve_modelB_row11_pair_189_222
  · exact degreeTwelve_modelB_row11_pair_189_223
  · exact degreeTwelve_modelB_row11_pair_190_220
  · exact degreeTwelve_modelB_row11_pair_190_221
  · exact degreeTwelve_modelB_row11_pair_190_222
  · exact degreeTwelve_modelB_row11_pair_190_223
  · exact degreeTwelve_modelB_row11_pair_191_220
  · exact degreeTwelve_modelB_row11_pair_191_221
  · exact degreeTwelve_modelB_row11_pair_191_222
  · exact degreeTwelve_modelB_row11_pair_191_223

theorem degreeTwelve_modelB_explicitUpperCell_11_13 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock11
      degreeTwelveModelBFrontierBlock13 = true := by
  rw [degreeTwelve_modelB_frontierBlock11_eq_flat, degreeTwelve_modelB_frontierBlock13_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_11_13_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_11_13_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_11_13_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_11_13_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_11_13_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_11_13_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_11_13_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_11_13_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_11_13_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_11_13_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_11_13_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_11_13_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_11_13_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_11_13_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_11_13_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_11_13_shard_3_3

end

end Submission.Section7LowIndexSearch
