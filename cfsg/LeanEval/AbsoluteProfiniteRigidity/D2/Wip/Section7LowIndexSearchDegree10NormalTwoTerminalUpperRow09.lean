module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexBalancedTerminalFrontier
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10NormalTwoExplicitFrontierData

@[expose] public section

/-! Terminal upper-grid cells for the degree-ten second normal form, row 9. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

theorem degreeTen_normalTwo_terminalUpperCell_9_9 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock09
      degreeTenNormalTwoFrontierBlock09 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_9_10 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock09
      degreeTenNormalTwoFrontierBlock10 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_9_11 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock09
      degreeTenNormalTwoFrontierBlock11 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_9_12 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock09
      degreeTenNormalTwoFrontierBlock12 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_9_13 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock09
      degreeTenNormalTwoFrontierBlock13 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_9_14 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock09
      degreeTenNormalTwoFrontierBlock14 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperRow_9
    (j : Fin 15) (h : 9 ≤ j.val) :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      (degreeTenNormalTwoFrontierBlocks ⟨9, by omega⟩)
      (degreeTenNormalTwoFrontierBlocks j) degreeTenModels = true := by
  fin_cases j
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · exact degreeTen_normalTwo_terminalUpperCell_9_9
  · exact degreeTen_normalTwo_terminalUpperCell_9_10
  · exact degreeTen_normalTwo_terminalUpperCell_9_11
  · exact degreeTen_normalTwo_terminalUpperCell_9_12
  · exact degreeTen_normalTwo_terminalUpperCell_9_13
  · exact degreeTen_normalTwo_terminalUpperCell_9_14

end

end Submission.Section7LowIndexSearch
