module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9NormalOneTerminalData
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexBalancedTerminalFrontier

@[expose] public section

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

theorem degreeNine_normalOne_terminalUpperCell_1_1 :
    checkNormalFormTerminalStateListsBalanced 0 normalNineOne
      degreeNineNormalOneFrontierBlock01 degreeNineNormalOneFrontierBlock01
      degreeNineModels = true := by
  apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
    0 normalNineOne _ _ degreeNineModels 4 4
  all_goals
    apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
      0 normalNineOne _ _ degreeNineModels 2 2
    all_goals
      apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
        0 normalNineOne _ _ degreeNineModels 1 1 <;> decide +kernel

theorem degreeNine_normalOne_terminalUpperCell_1_2 :
    checkNormalFormTerminalStateListsBalanced 0 normalNineOne
      degreeNineNormalOneFrontierBlock01 degreeNineNormalOneFrontierBlock02
      degreeNineModels = true := by
  apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
    0 normalNineOne _ _ degreeNineModels 4 4
  all_goals
    apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
      0 normalNineOne _ _ degreeNineModels 2 2
    all_goals
      apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
        0 normalNineOne _ _ degreeNineModels 1 1 <;> decide +kernel

theorem degreeNine_normalOne_terminalUpperRow_1
    (j : Fin 3) (h : 1 ≤ j.val) :
    checkNormalFormTerminalStateListsBalanced 0 normalNineOne
      (degreeNineNormalOneFrontierBlocks ⟨1, by omega⟩)
      (degreeNineNormalOneFrontierBlocks j) degreeNineModels = true := by
  fin_cases j
  · simp at h
  · exact degreeNine_normalOne_terminalUpperCell_1_1
  · exact degreeNine_normalOne_terminalUpperCell_1_2

end

end Submission.Section7LowIndexSearch

