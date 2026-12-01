module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexBalancedTerminalFrontier
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10NormalTwoExplicitFrontierData

@[expose] public section

/-! Terminal upper-grid cells for the degree-ten second normal form, row 0. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

theorem degreeTen_normalTwo_terminalUpperCell_0_0 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock00
      degreeTenNormalTwoFrontierBlock00 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_0_1 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock00
      degreeTenNormalTwoFrontierBlock01 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_0_2 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock00
      degreeTenNormalTwoFrontierBlock02 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_0_3 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock00
      degreeTenNormalTwoFrontierBlock03 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_0_4 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock00
      degreeTenNormalTwoFrontierBlock04 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_0_5 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock00
      degreeTenNormalTwoFrontierBlock05 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_0_6 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock00
      degreeTenNormalTwoFrontierBlock06 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_0_7 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock00
      degreeTenNormalTwoFrontierBlock07 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_0_8 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock00
      degreeTenNormalTwoFrontierBlock08 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_0_9 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock00
      degreeTenNormalTwoFrontierBlock09 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_0_10 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock00
      degreeTenNormalTwoFrontierBlock10 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_0_11 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock00
      degreeTenNormalTwoFrontierBlock11 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_0_12 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock00
      degreeTenNormalTwoFrontierBlock12 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_0_13 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock00
      degreeTenNormalTwoFrontierBlock13 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_0_14 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock00
      degreeTenNormalTwoFrontierBlock14 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperRow_0
    (j : Fin 15) (h : 0 ≤ j.val) :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      (degreeTenNormalTwoFrontierBlocks ⟨0, by omega⟩)
      (degreeTenNormalTwoFrontierBlocks j) degreeTenModels = true := by
  fin_cases j
  · exact degreeTen_normalTwo_terminalUpperCell_0_0
  · exact degreeTen_normalTwo_terminalUpperCell_0_1
  · exact degreeTen_normalTwo_terminalUpperCell_0_2
  · exact degreeTen_normalTwo_terminalUpperCell_0_3
  · exact degreeTen_normalTwo_terminalUpperCell_0_4
  · exact degreeTen_normalTwo_terminalUpperCell_0_5
  · exact degreeTen_normalTwo_terminalUpperCell_0_6
  · exact degreeTen_normalTwo_terminalUpperCell_0_7
  · exact degreeTen_normalTwo_terminalUpperCell_0_8
  · exact degreeTen_normalTwo_terminalUpperCell_0_9
  · exact degreeTen_normalTwo_terminalUpperCell_0_10
  · exact degreeTen_normalTwo_terminalUpperCell_0_11
  · exact degreeTen_normalTwo_terminalUpperCell_0_12
  · exact degreeTen_normalTwo_terminalUpperCell_0_13
  · exact degreeTen_normalTwo_terminalUpperCell_0_14

end

end Submission.Section7LowIndexSearch

