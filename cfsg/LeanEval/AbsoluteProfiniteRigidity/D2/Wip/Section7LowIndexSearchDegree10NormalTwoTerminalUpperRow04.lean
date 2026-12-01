module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexBalancedTerminalFrontier
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10NormalTwoExplicitFrontierData

@[expose] public section

/-! Terminal upper-grid cells for the degree-ten second normal form, row 4. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

theorem degreeTen_normalTwo_terminalUpperCell_4_4 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock04
      degreeTenNormalTwoFrontierBlock04 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_4_5 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock04
      degreeTenNormalTwoFrontierBlock05 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_4_6 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock04
      degreeTenNormalTwoFrontierBlock06 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_4_7 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock04
      degreeTenNormalTwoFrontierBlock07 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_4_8 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock04
      degreeTenNormalTwoFrontierBlock08 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_4_9 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock04
      degreeTenNormalTwoFrontierBlock09 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_4_10 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock04
      degreeTenNormalTwoFrontierBlock10 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_4_11 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock04
      degreeTenNormalTwoFrontierBlock11 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_4_12 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock04
      degreeTenNormalTwoFrontierBlock12 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_4_13 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock04
      degreeTenNormalTwoFrontierBlock13 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_4_14 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock04
      degreeTenNormalTwoFrontierBlock14 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperRow_4
    (j : Fin 15) (h : 4 ≤ j.val) :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      (degreeTenNormalTwoFrontierBlocks ⟨4, by omega⟩)
      (degreeTenNormalTwoFrontierBlocks j) degreeTenModels = true := by
  fin_cases j
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · exact degreeTen_normalTwo_terminalUpperCell_4_4
  · exact degreeTen_normalTwo_terminalUpperCell_4_5
  · exact degreeTen_normalTwo_terminalUpperCell_4_6
  · exact degreeTen_normalTwo_terminalUpperCell_4_7
  · exact degreeTen_normalTwo_terminalUpperCell_4_8
  · exact degreeTen_normalTwo_terminalUpperCell_4_9
  · exact degreeTen_normalTwo_terminalUpperCell_4_10
  · exact degreeTen_normalTwo_terminalUpperCell_4_11
  · exact degreeTen_normalTwo_terminalUpperCell_4_12
  · exact degreeTen_normalTwo_terminalUpperCell_4_13
  · exact degreeTen_normalTwo_terminalUpperCell_4_14

end

end Submission.Section7LowIndexSearch
