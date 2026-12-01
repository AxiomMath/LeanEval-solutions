module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexBalancedTerminalFrontier
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10NormalTwoExplicitFrontierData

@[expose] public section

/-! Terminal upper-grid cells for the degree-ten second normal form, row 7. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

theorem degreeTen_normalTwo_terminalUpperCell_7_7 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock07
      degreeTenNormalTwoFrontierBlock07 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_7_8 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock07
      degreeTenNormalTwoFrontierBlock08 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_7_9 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock07
      degreeTenNormalTwoFrontierBlock09 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_7_10 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock07
      degreeTenNormalTwoFrontierBlock10 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_7_11 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock07
      degreeTenNormalTwoFrontierBlock11 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_7_12 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock07
      degreeTenNormalTwoFrontierBlock12 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_7_13 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock07
      degreeTenNormalTwoFrontierBlock13 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_7_14 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock07
      degreeTenNormalTwoFrontierBlock14 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperRow_7
    (j : Fin 15) (h : 7 ≤ j.val) :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      (degreeTenNormalTwoFrontierBlocks ⟨7, by omega⟩)
      (degreeTenNormalTwoFrontierBlocks j) degreeTenModels = true := by
  fin_cases j
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · exact degreeTen_normalTwo_terminalUpperCell_7_7
  · exact degreeTen_normalTwo_terminalUpperCell_7_8
  · exact degreeTen_normalTwo_terminalUpperCell_7_9
  · exact degreeTen_normalTwo_terminalUpperCell_7_10
  · exact degreeTen_normalTwo_terminalUpperCell_7_11
  · exact degreeTen_normalTwo_terminalUpperCell_7_12
  · exact degreeTen_normalTwo_terminalUpperCell_7_13
  · exact degreeTen_normalTwo_terminalUpperCell_7_14

end

end Submission.Section7LowIndexSearch
