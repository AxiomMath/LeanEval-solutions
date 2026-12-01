module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexBalancedTerminalFrontier
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10NormalTwoExplicitFrontierData

@[expose] public section

/-! Terminal upper-grid cells for the degree-ten second normal form, row 5. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

theorem degreeTen_normalTwo_terminalUpperCell_5_5 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock05
      degreeTenNormalTwoFrontierBlock05 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_5_6 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock05
      degreeTenNormalTwoFrontierBlock06 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_5_7 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock05
      degreeTenNormalTwoFrontierBlock07 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_5_8 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock05
      degreeTenNormalTwoFrontierBlock08 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_5_9 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock05
      degreeTenNormalTwoFrontierBlock09 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_5_10 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock05
      degreeTenNormalTwoFrontierBlock10 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_5_11 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock05
      degreeTenNormalTwoFrontierBlock11 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_5_12 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock05
      degreeTenNormalTwoFrontierBlock12 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_5_13 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock05
      degreeTenNormalTwoFrontierBlock13 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_5_14 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock05
      degreeTenNormalTwoFrontierBlock14 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperRow_5
    (j : Fin 15) (h : 5 ≤ j.val) :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      (degreeTenNormalTwoFrontierBlocks ⟨5, by omega⟩)
      (degreeTenNormalTwoFrontierBlocks j) degreeTenModels = true := by
  fin_cases j
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · exact degreeTen_normalTwo_terminalUpperCell_5_5
  · exact degreeTen_normalTwo_terminalUpperCell_5_6
  · exact degreeTen_normalTwo_terminalUpperCell_5_7
  · exact degreeTen_normalTwo_terminalUpperCell_5_8
  · exact degreeTen_normalTwo_terminalUpperCell_5_9
  · exact degreeTen_normalTwo_terminalUpperCell_5_10
  · exact degreeTen_normalTwo_terminalUpperCell_5_11
  · exact degreeTen_normalTwo_terminalUpperCell_5_12
  · exact degreeTen_normalTwo_terminalUpperCell_5_13
  · exact degreeTen_normalTwo_terminalUpperCell_5_14

end

end Submission.Section7LowIndexSearch
