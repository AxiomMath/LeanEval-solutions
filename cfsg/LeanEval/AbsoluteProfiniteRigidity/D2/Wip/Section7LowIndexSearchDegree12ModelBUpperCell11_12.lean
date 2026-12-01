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

private theorem degreeTwelve_modelB_row11_pair_184_192 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState192.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState192.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState192.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_193 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState193.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState193.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState193.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_194 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState194.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState194.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState194.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_184_195 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState195.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState184.value degreeTwelveModelBFlatFrontierState195.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState184.value, degreeTwelveModelBFlatFrontierState195.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_192 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState192.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState192.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState192.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_193 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState193.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState193.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState193.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_194 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState194.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState194.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState194.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_185_195 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState195.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState185.value degreeTwelveModelBFlatFrontierState195.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState185.value, degreeTwelveModelBFlatFrontierState195.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_192 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState192.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState192.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState192.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12E
    (![0, 2, 1, 3]) (![1, 2, 2, 0])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_193 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState193.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState193.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState193.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_194 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState194.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState194.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState194.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_186_195 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState195.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState186.value degreeTwelveModelBFlatFrontierState195.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState186.value, degreeTwelveModelBFlatFrontierState195.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_192 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState192.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState192.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState192.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_193 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState193.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState193.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState193.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12E
    (![0, 2, 1, 3]) (![1, 2, 1, 0])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_194 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState194.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState194.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState194.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_187_195 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState195.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState187.value degreeTwelveModelBFlatFrontierState195.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState187.value, degreeTwelveModelBFlatFrontierState195.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_192 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState192.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState192.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState192.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_193 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState193.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState193.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState193.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_194 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState194.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState194.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState194.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_188_195 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState195.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState188.value degreeTwelveModelBFlatFrontierState195.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState188.value, degreeTwelveModelBFlatFrontierState195.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_192 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState192.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState192.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState192.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12D
    (![0, 2, 1, 3]) (![1, 2, 2, 2])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_193 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState193.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState193.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState193.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_194 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState194.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState194.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState194.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_189_195 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState195.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState189.value degreeTwelveModelBFlatFrontierState195.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState189.value, degreeTwelveModelBFlatFrontierState195.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_192 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState192.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState192.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState192.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_193 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState193.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState193.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState193.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12D
    (![0, 2, 1, 3]) (![1, 2, 1, 2])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_194 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState194.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState194.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState194.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_190_195 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState195.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState190.value degreeTwelveModelBFlatFrontierState195.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState190.value, degreeTwelveModelBFlatFrontierState195.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_192 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState192.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState192.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState192.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12D
    (![0, 1, 3, 2]) (![0, 2, 0, 1])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_193 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState193.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState193.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState193.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  right
  apply degreeTwelve_modelB_row11_outcome_of_explicitWitness 0 _ model12E
    (![0, 1, 3, 2]) (![0, 2, 0, 1])
  · simp [degreeTwelveFourCycleModels]
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_194 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState194.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState194.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState194.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_row11_pair_191_195 :
    (checkedDegreeTwelveInitialCycleInvariant
      ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState195.value⟩ ||
      (!terminalCubeCompatibleB degreeTwelveModelBFlatFrontierState191.value degreeTwelveModelBFlatFrontierState195.value ||
        checkedOutcomeDegreeTwelveB 0
          ⟨model12B.x, degreeTwelveModelBFlatFrontierState191.value, degreeTwelveModelBFlatFrontierState195.value⟩)) = true := by
  rw [Bool.or_eq_true]
  right
  rw [Bool.or_eq_true]
  left
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_12_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock12.take 8).take 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_12_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock12.take 8).drop 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_12_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock12.drop 8).take 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_12_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock12.drop 8).drop 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_12_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock12.take 8).take 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_12_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock12.take 8).drop 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_12_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock12.drop 8).take 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_12_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock12.drop 8).drop 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_12_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock12.take 8).take 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState184, degreeTwelveModelBFlatFrontierState185, degreeTwelveModelBFlatFrontierState186, degreeTwelveModelBFlatFrontierState187] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState192, degreeTwelveModelBFlatFrontierState193, degreeTwelveModelBFlatFrontierState194, degreeTwelveModelBFlatFrontierState195] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_184_192
  · exact degreeTwelve_modelB_row11_pair_184_193
  · exact degreeTwelve_modelB_row11_pair_184_194
  · exact degreeTwelve_modelB_row11_pair_184_195
  · exact degreeTwelve_modelB_row11_pair_185_192
  · exact degreeTwelve_modelB_row11_pair_185_193
  · exact degreeTwelve_modelB_row11_pair_185_194
  · exact degreeTwelve_modelB_row11_pair_185_195
  · exact degreeTwelve_modelB_row11_pair_186_192
  · exact degreeTwelve_modelB_row11_pair_186_193
  · exact degreeTwelve_modelB_row11_pair_186_194
  · exact degreeTwelve_modelB_row11_pair_186_195
  · exact degreeTwelve_modelB_row11_pair_187_192
  · exact degreeTwelve_modelB_row11_pair_187_193
  · exact degreeTwelve_modelB_row11_pair_187_194
  · exact degreeTwelve_modelB_row11_pair_187_195

private theorem degreeTwelve_modelB_explicitUpperCell_11_12_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock12.take 8).drop 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_12_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock12.drop 8).take 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_12_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock12.drop 8).drop 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_12_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock12.take 8).take 4) = true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  change row ∈ [degreeTwelveModelBFlatFrontierState188, degreeTwelveModelBFlatFrontierState189, degreeTwelveModelBFlatFrontierState190, degreeTwelveModelBFlatFrontierState191] at hrow
  change candidate ∈ [degreeTwelveModelBFlatFrontierState192, degreeTwelveModelBFlatFrontierState193, degreeTwelveModelBFlatFrontierState194, degreeTwelveModelBFlatFrontierState195] at hcandidate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow hcandidate
  rcases hrow with rfl | rfl | rfl | rfl <;>
    rcases hcandidate with rfl | rfl | rfl | rfl
  · exact degreeTwelve_modelB_row11_pair_188_192
  · exact degreeTwelve_modelB_row11_pair_188_193
  · exact degreeTwelve_modelB_row11_pair_188_194
  · exact degreeTwelve_modelB_row11_pair_188_195
  · exact degreeTwelve_modelB_row11_pair_189_192
  · exact degreeTwelve_modelB_row11_pair_189_193
  · exact degreeTwelve_modelB_row11_pair_189_194
  · exact degreeTwelve_modelB_row11_pair_189_195
  · exact degreeTwelve_modelB_row11_pair_190_192
  · exact degreeTwelve_modelB_row11_pair_190_193
  · exact degreeTwelve_modelB_row11_pair_190_194
  · exact degreeTwelve_modelB_row11_pair_190_195
  · exact degreeTwelve_modelB_row11_pair_191_192
  · exact degreeTwelve_modelB_row11_pair_191_193
  · exact degreeTwelve_modelB_row11_pair_191_194
  · exact degreeTwelve_modelB_row11_pair_191_195

private theorem degreeTwelve_modelB_explicitUpperCell_11_12_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock12.take 8).drop 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_12_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock12.drop 8).take 4) = true := by
  decide +kernel

private theorem degreeTwelve_modelB_explicitUpperCell_11_12_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock12.drop 8).drop 4) = true := by
  decide +kernel

theorem degreeTwelve_modelB_explicitUpperCell_11_12 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock11
      degreeTwelveModelBFrontierBlock12 = true := by
  rw [degreeTwelve_modelB_frontierBlock11_eq_flat, degreeTwelve_modelB_frontierBlock12_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_11_12_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_11_12_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_11_12_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_11_12_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_11_12_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_11_12_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_11_12_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_11_12_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_11_12_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_11_12_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_11_12_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_11_12_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_11_12_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_11_12_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_11_12_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_11_12_shard_3_3

end

end Submission.Section7LowIndexSearch
