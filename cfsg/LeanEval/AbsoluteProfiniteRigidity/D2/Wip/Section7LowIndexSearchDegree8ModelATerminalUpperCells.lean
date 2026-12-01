module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree8ModelATerminalData
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexBalancedTerminalFrontier

@[expose] public section

/-! Terminal upper-grid cells for the difficult degree-eight normal form. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

theorem degreeEight_modelA_terminalUpperCell_0_0 :
    checkNormalFormTerminalStateListsBalanced 0 model8A.x
      degreeEightModelAFrontierBlock00 degreeEightModelAFrontierBlock00
      degreeEightModels = true := by rfl

theorem degreeEight_modelA_terminalUpperCell_0_1 :
    checkNormalFormTerminalStateListsBalanced 0 model8A.x
      degreeEightModelAFrontierBlock00 degreeEightModelAFrontierBlock01
      degreeEightModels = true := by rfl

theorem degreeEight_modelA_terminalUpperCell_0_2 :
    checkNormalFormTerminalStateListsBalanced 0 model8A.x
      degreeEightModelAFrontierBlock00 degreeEightModelAFrontierBlock02
      degreeEightModels = true := by rfl

theorem degreeEight_modelA_terminalUpperCell_0_3 :
    checkNormalFormTerminalStateListsBalanced 0 model8A.x
      degreeEightModelAFrontierBlock00 degreeEightModelAFrontierBlock03
      degreeEightModels = true := by rfl

theorem degreeEight_modelA_terminalUpperCell_0_4 :
    checkNormalFormTerminalStateListsBalanced 0 model8A.x
      degreeEightModelAFrontierBlock00 degreeEightModelAFrontierBlock04
      degreeEightModels = true := by rfl

theorem degreeEight_modelA_terminalUpperCell_1_1 :
    checkNormalFormTerminalStateListsBalanced 0 model8A.x
      degreeEightModelAFrontierBlock01 degreeEightModelAFrontierBlock01
      degreeEightModels = true := by
  apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
    0 model8A.x _ _ degreeEightModels 4 4
  all_goals
    apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
      0 model8A.x _ _ degreeEightModels 2 2
    all_goals
      apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
        0 model8A.x _ _ degreeEightModels 1 1 <;> decide +kernel

theorem degreeEight_modelA_terminalUpperCell_1_2 :
    checkNormalFormTerminalStateListsBalanced 0 model8A.x
      degreeEightModelAFrontierBlock01 degreeEightModelAFrontierBlock02
      degreeEightModels = true := by
  apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
    0 model8A.x _ _ degreeEightModels 4 4
  all_goals
    apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
      0 model8A.x _ _ degreeEightModels 2 2
    all_goals
      apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
        0 model8A.x _ _ degreeEightModels 1 1 <;> decide +kernel

theorem degreeEight_modelA_terminalUpperCell_1_3 :
    checkNormalFormTerminalStateListsBalanced 0 model8A.x
      degreeEightModelAFrontierBlock01 degreeEightModelAFrontierBlock03
      degreeEightModels = true := by
  apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
    0 model8A.x _ _ degreeEightModels 4 4
  all_goals
    apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
      0 model8A.x _ _ degreeEightModels 2 2
    all_goals
      apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
        0 model8A.x _ _ degreeEightModels 1 1 <;> decide +kernel

theorem degreeEight_modelA_terminalUpperCell_1_4 :
    checkNormalFormTerminalStateListsBalanced 0 model8A.x
      degreeEightModelAFrontierBlock01 degreeEightModelAFrontierBlock04
      degreeEightModels = true := by
  apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
    0 model8A.x _ _ degreeEightModels 4 4
  all_goals
    apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
      0 model8A.x _ _ degreeEightModels 2 2
    all_goals
      apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
        0 model8A.x _ _ degreeEightModels 1 1 <;> decide +kernel

theorem degreeEight_modelA_terminalUpperCell_2_2 :
    checkNormalFormTerminalStateListsBalanced 0 model8A.x
      degreeEightModelAFrontierBlock02 degreeEightModelAFrontierBlock02
      degreeEightModels = true := by
  apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
    0 model8A.x _ _ degreeEightModels 4 4
  all_goals
    apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
      0 model8A.x _ _ degreeEightModels 2 2
    all_goals
      apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
        0 model8A.x _ _ degreeEightModels 1 1 <;> decide +kernel

theorem degreeEight_modelA_terminalUpperCell_2_3 :
    checkNormalFormTerminalStateListsBalanced 0 model8A.x
      degreeEightModelAFrontierBlock02 degreeEightModelAFrontierBlock03
      degreeEightModels = true := by
  apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
    0 model8A.x _ _ degreeEightModels 4 4
  all_goals
    apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
      0 model8A.x _ _ degreeEightModels 2 2
    all_goals
      apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
        0 model8A.x _ _ degreeEightModels 1 1 <;> decide +kernel

theorem degreeEight_modelA_terminalUpperCell_2_4 :
    checkNormalFormTerminalStateListsBalanced 0 model8A.x
      degreeEightModelAFrontierBlock02 degreeEightModelAFrontierBlock04
      degreeEightModels = true := by
  apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
    0 model8A.x _ _ degreeEightModels 4 4
  all_goals
    apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
      0 model8A.x _ _ degreeEightModels 2 2
    all_goals
      apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
        0 model8A.x _ _ degreeEightModels 1 1 <;> decide +kernel

theorem degreeEight_modelA_terminalUpperCell_3_3 :
    checkNormalFormTerminalStateListsBalanced 0 model8A.x
      degreeEightModelAFrontierBlock03 degreeEightModelAFrontierBlock03
      degreeEightModels = true := by
  apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
    0 model8A.x _ _ degreeEightModels 4 4
  all_goals
    apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
      0 model8A.x _ _ degreeEightModels 2 2
    all_goals
      apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
        0 model8A.x _ _ degreeEightModels 1 1 <;> decide +kernel

theorem degreeEight_modelA_terminalUpperCell_3_4 :
    checkNormalFormTerminalStateListsBalanced 0 model8A.x
      degreeEightModelAFrontierBlock03 degreeEightModelAFrontierBlock04
      degreeEightModels = true := by
  apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
    0 model8A.x _ _ degreeEightModels 4 4
  all_goals
    apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
      0 model8A.x _ _ degreeEightModels 2 2
    all_goals
      apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
        0 model8A.x _ _ degreeEightModels 1 1 <;> decide +kernel

theorem degreeEight_modelA_terminalUpperCell_4_4 :
    checkNormalFormTerminalStateListsBalanced 0 model8A.x
      degreeEightModelAFrontierBlock04 degreeEightModelAFrontierBlock04
      degreeEightModels = true := by
  apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
    0 model8A.x _ _ degreeEightModels 4 4
  all_goals
    apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
      0 model8A.x _ _ degreeEightModels 2 2
    all_goals
      apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
        0 model8A.x _ _ degreeEightModels 1 1 <;> decide +kernel

end

end Submission.Section7LowIndexSearch
