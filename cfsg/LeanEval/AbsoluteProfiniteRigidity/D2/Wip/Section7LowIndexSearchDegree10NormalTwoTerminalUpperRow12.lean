module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexBalancedTerminalFrontier
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10NormalTwoExplicitFrontierData

@[expose] public section

/-! Terminal upper-grid cells for the degree-ten second normal form, row 12. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

theorem degreeTen_normalTwo_terminalUpperCell_12_12 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock12
      degreeTenNormalTwoFrontierBlock12 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_12_13 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock12
      degreeTenNormalTwoFrontierBlock13 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperCell_12_14 :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      degreeTenNormalTwoFrontierBlock12
      degreeTenNormalTwoFrontierBlock14 degreeTenModels = true := by rfl

theorem degreeTen_normalTwo_terminalUpperRow_12
    (j : Fin 15) (h : 12 ≤ j.val) :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      (degreeTenNormalTwoFrontierBlocks ⟨12, by omega⟩)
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
  · simp at h
  · simp at h
  · simp at h
  · exact degreeTen_normalTwo_terminalUpperCell_12_12
  · exact degreeTen_normalTwo_terminalUpperCell_12_13
  · exact degreeTen_normalTwo_terminalUpperCell_12_14

end

end Submission.Section7LowIndexSearch
