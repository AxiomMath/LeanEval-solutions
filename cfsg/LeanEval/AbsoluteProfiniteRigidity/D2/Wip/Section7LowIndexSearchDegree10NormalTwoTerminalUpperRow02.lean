module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexBalancedTerminalFrontier
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10NormalTwoExplicitFrontierData

@[expose] public section

/-! Terminal upper-grid cells for the degree-ten second normal form, row 2. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

theorem degreeTen_normalTwo_terminalUpperCell_2_2 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock02
      degreeTenNormalTwoFrontierBlock02 degreeTenModels = true := by
  apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
    (rowSplit := 5) (candidateSplit := 5)
  all_goals
    apply checkNormalFormTerminalStateListsBalanced_eq_true_of_split
      (rowSplit := 2) (candidateSplit := 2) <;> rfl

theorem degreeTen_normalTwo_terminalUpperCell_2_3 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock02
      degreeTenNormalTwoFrontierBlock03 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_2_4 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock02
      degreeTenNormalTwoFrontierBlock04 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_2_5 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock02
      degreeTenNormalTwoFrontierBlock05 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_2_6 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock02
      degreeTenNormalTwoFrontierBlock06 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_2_7 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock02
      degreeTenNormalTwoFrontierBlock07 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_2_8 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock02
      degreeTenNormalTwoFrontierBlock08 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_2_9 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock02
      degreeTenNormalTwoFrontierBlock09 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_2_10 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock02
      degreeTenNormalTwoFrontierBlock10 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_2_11 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock02
      degreeTenNormalTwoFrontierBlock11 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_2_12 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock02
      degreeTenNormalTwoFrontierBlock12 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_2_13 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock02
      degreeTenNormalTwoFrontierBlock13 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_2_14 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock02
      degreeTenNormalTwoFrontierBlock14 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperRow_2
    (j : Fin 15) (h : 2 ≤ j.val) :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      (degreeTenNormalTwoFrontierBlocks ⟨2, by omega⟩)
      (degreeTenNormalTwoFrontierBlocks j) degreeTenModels = true := by
  fin_cases j
  · simp at h
  · simp at h
  · exact degreeTen_normalTwo_terminalUpperCell_2_2
  · exact degreeTen_normalTwo_terminalUpperCell_2_3
  · exact degreeTen_normalTwo_terminalUpperCell_2_4
  · exact degreeTen_normalTwo_terminalUpperCell_2_5
  · exact degreeTen_normalTwo_terminalUpperCell_2_6
  · exact degreeTen_normalTwo_terminalUpperCell_2_7
  · exact degreeTen_normalTwo_terminalUpperCell_2_8
  · exact degreeTen_normalTwo_terminalUpperCell_2_9
  · exact degreeTen_normalTwo_terminalUpperCell_2_10
  · exact degreeTen_normalTwo_terminalUpperCell_2_11
  · exact degreeTen_normalTwo_terminalUpperCell_2_12
  · exact degreeTen_normalTwo_terminalUpperCell_2_13
  · exact degreeTen_normalTwo_terminalUpperCell_2_14

end

end Submission.Section7LowIndexSearch
