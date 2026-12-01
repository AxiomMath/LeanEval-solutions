module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree7NormalOneTerminalData
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexBalancedTerminalFrontier

@[expose] public section

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

theorem degreeSeven_normalOne_terminalUpperCell_1_1 :
    checkNormalFormTerminalStateListsBalanced 0 normalSevenOne
      degreeSevenNormalOneFrontierBlock01 degreeSevenNormalOneFrontierBlock01
      degreeSevenModels = true := by
  apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
    0 normalSevenOne _ _ degreeSevenModels 4 4
  all_goals
    apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
      0 normalSevenOne _ _ degreeSevenModels 2 2
    all_goals
      apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
        0 normalSevenOne _ _ degreeSevenModels 1 1 <;> decide +kernel

theorem degreeSeven_normalOne_terminalUpperRow_1
    (j : Fin 2) (h : 1 ≤ j.val) :
    checkNormalFormTerminalStateListsBalanced 0 normalSevenOne
      (degreeSevenNormalOneFrontierBlocks ⟨1, by omega⟩)
      (degreeSevenNormalOneFrontierBlocks j) degreeSevenModels = true := by
  fin_cases j
  · simp at h
  · exact degreeSeven_normalOne_terminalUpperCell_1_1

end

end Submission.Section7LowIndexSearch

