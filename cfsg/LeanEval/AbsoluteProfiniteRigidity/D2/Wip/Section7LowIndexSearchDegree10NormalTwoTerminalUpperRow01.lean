module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexBalancedTerminalFrontier
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10NormalTwoExplicitFrontierData

@[expose] public section

/-! Terminal upper-grid cells for the degree-ten second normal form, row 1. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

theorem degreeTen_normalTwo_terminalUpperCell_1_1 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock01
      degreeTenNormalTwoFrontierBlock01 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_1_2 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock01
      degreeTenNormalTwoFrontierBlock02 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_1_3 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock01
      degreeTenNormalTwoFrontierBlock03 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_1_4 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock01
      degreeTenNormalTwoFrontierBlock04 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_1_5 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock01
      degreeTenNormalTwoFrontierBlock05 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_1_6 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock01
      degreeTenNormalTwoFrontierBlock06 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_1_7 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock01
      degreeTenNormalTwoFrontierBlock07 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_1_8 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock01
      degreeTenNormalTwoFrontierBlock08 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_1_9 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock01
      degreeTenNormalTwoFrontierBlock09 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_1_10 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock01
      degreeTenNormalTwoFrontierBlock10 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_1_11 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock01
      degreeTenNormalTwoFrontierBlock11 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_1_12 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock01
      degreeTenNormalTwoFrontierBlock12 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_1_13 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock01
      degreeTenNormalTwoFrontierBlock13 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_1_14 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock01
      degreeTenNormalTwoFrontierBlock14 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperRow_1
    (j : Fin 15) (h : 1 ≤ j.val) :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      (degreeTenNormalTwoFrontierBlocks ⟨1, by omega⟩)
      (degreeTenNormalTwoFrontierBlocks j) degreeTenModels = true := by
  fin_cases j
  · simp at h
  · exact degreeTen_normalTwo_terminalUpperCell_1_1
  · exact degreeTen_normalTwo_terminalUpperCell_1_2
  · exact degreeTen_normalTwo_terminalUpperCell_1_3
  · exact degreeTen_normalTwo_terminalUpperCell_1_4
  · exact degreeTen_normalTwo_terminalUpperCell_1_5
  · exact degreeTen_normalTwo_terminalUpperCell_1_6
  · exact degreeTen_normalTwo_terminalUpperCell_1_7
  · exact degreeTen_normalTwo_terminalUpperCell_1_8
  · exact degreeTen_normalTwo_terminalUpperCell_1_9
  · exact degreeTen_normalTwo_terminalUpperCell_1_10
  · exact degreeTen_normalTwo_terminalUpperCell_1_11
  · exact degreeTen_normalTwo_terminalUpperCell_1_12
  · exact degreeTen_normalTwo_terminalUpperCell_1_13
  · exact degreeTen_normalTwo_terminalUpperCell_1_14

end

end Submission.Section7LowIndexSearch
