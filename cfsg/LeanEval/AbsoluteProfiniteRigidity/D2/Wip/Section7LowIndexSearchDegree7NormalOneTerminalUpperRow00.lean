module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree7NormalOneTerminalData
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexBalancedTerminalFrontier

@[expose] public section

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

theorem degreeSeven_normalOne_terminalUpperCell_0_0 :
    checkNormalFormTerminalStateListsBalanced 0 normalSevenOne
      degreeSevenNormalOneFrontierBlock00 degreeSevenNormalOneFrontierBlock00
      degreeSevenModels = true := by
  apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
    0 normalSevenOne _ _ degreeSevenModels 4 4
  all_goals
    apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
      0 normalSevenOne _ _ degreeSevenModels 2 2
    all_goals
      apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
        0 normalSevenOne _ _ degreeSevenModels 1 1 <;> decide +kernel

theorem degreeSeven_normalOne_terminalUpperCell_0_1 :
    checkNormalFormTerminalStateListsBalanced 0 normalSevenOne
      degreeSevenNormalOneFrontierBlock00 degreeSevenNormalOneFrontierBlock01
      degreeSevenModels = true := by
  apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
    0 normalSevenOne _ _ degreeSevenModels 4 4
  all_goals
    apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
      0 normalSevenOne _ _ degreeSevenModels 2 2
    all_goals
      apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
        0 normalSevenOne _ _ degreeSevenModels 1 1 <;> decide +kernel

theorem degreeSeven_normalOne_terminalUpperRow_0
    (j : Fin 2) (h : 0 ≤ j.val) :
    checkNormalFormTerminalStateListsBalanced 0 normalSevenOne
      (degreeSevenNormalOneFrontierBlocks ⟨0, by omega⟩)
      (degreeSevenNormalOneFrontierBlocks j) degreeSevenModels = true := by
  fin_cases j
  · exact degreeSeven_normalOne_terminalUpperCell_0_0
  · exact degreeSeven_normalOne_terminalUpperCell_0_1

end

end Submission.Section7LowIndexSearch

