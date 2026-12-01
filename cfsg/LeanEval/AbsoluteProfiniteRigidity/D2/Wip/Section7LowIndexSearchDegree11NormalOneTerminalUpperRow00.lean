module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree11NormalOneTerminalData
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexBalancedTerminalFrontier

@[expose] public section

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

theorem degreeEleven_normalOne_terminalUpperCell_0_0 :
    checkNormalFormTerminalStateListsBalanced 0 normalElevenOne
      (degreeElevenNormalOneFrontierBlocks ⟨0, by omega⟩)
      (degreeElevenNormalOneFrontierBlocks ⟨0, by omega⟩) degreeElevenModels = true := by
  apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
    0 normalElevenOne _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
      0 normalElevenOne _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
        0 normalElevenOne _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalOne_terminalUpperCell_0_1 :
    checkNormalFormTerminalStateListsBalanced 0 normalElevenOne
      (degreeElevenNormalOneFrontierBlocks ⟨0, by omega⟩)
      (degreeElevenNormalOneFrontierBlocks ⟨1, by omega⟩) degreeElevenModels = true := by
  apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
    0 normalElevenOne _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
      0 normalElevenOne _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
        0 normalElevenOne _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalOne_terminalUpperCell_0_2 :
    checkNormalFormTerminalStateListsBalanced 0 normalElevenOne
      (degreeElevenNormalOneFrontierBlocks ⟨0, by omega⟩)
      (degreeElevenNormalOneFrontierBlocks ⟨2, by omega⟩) degreeElevenModels = true := by
  apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
    0 normalElevenOne _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
      0 normalElevenOne _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
        0 normalElevenOne _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalOne_terminalUpperCell_0_3 :
    checkNormalFormTerminalStateListsBalanced 0 normalElevenOne
      (degreeElevenNormalOneFrontierBlocks ⟨0, by omega⟩)
      (degreeElevenNormalOneFrontierBlocks ⟨3, by omega⟩) degreeElevenModels = true := by
  apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
    0 normalElevenOne _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
      0 normalElevenOne _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
        0 normalElevenOne _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalOne_terminalUpperRow_0
    (j : Fin 4) (h : 0 ≤ j.val) :
    checkNormalFormTerminalStateListsBalanced 0 normalElevenOne
      (degreeElevenNormalOneFrontierBlocks ⟨0, by omega⟩)
      (degreeElevenNormalOneFrontierBlocks j) degreeElevenModels = true := by
  fin_cases j
  · exact degreeEleven_normalOne_terminalUpperCell_0_0
  · exact degreeEleven_normalOne_terminalUpperCell_0_1
  · exact degreeEleven_normalOne_terminalUpperCell_0_2
  · exact degreeEleven_normalOne_terminalUpperCell_0_3

end

end Submission.Section7LowIndexSearch
