module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10NormalTwoExplicitFrontierCover
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10NormalTwoTerminalUpperRow00
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10NormalTwoTerminalUpperRow01
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10NormalTwoTerminalUpperRow02
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10NormalTwoTerminalUpperRow03
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10NormalTwoTerminalUpperRow04
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10NormalTwoTerminalUpperRow05
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10NormalTwoTerminalUpperRow06
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10NormalTwoTerminalUpperRow07
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10NormalTwoTerminalUpperRow08
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10NormalTwoTerminalUpperRow09
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10NormalTwoTerminalUpperRow10
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10NormalTwoTerminalUpperRow11
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10NormalTwoTerminalUpperRow12
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10NormalTwoTerminalUpperRow13
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10NormalTwoTerminalUpperRow14

@[expose] public section

/-! Assembly of the explicit terminal upper grid for the difficult degree-ten normal form. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

def degreeTenSwapRelabelling : Equiv.Perm (Fin 10) where
  toFun := ![0, 1, 2, 6, 7, 8, 3, 4, 5, 9]
  invFun := ![0, 1, 2, 6, 7, 8, 3, 4, 5, 9]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private theorem degreeTenSwapRelabelling_spec :
    IsConjugatingRelabelling degreeTenSwapRelabelling
      (swapYZ model10) model10 := by
  constructor
  · apply Equiv.ext
    intro i
    fin_cases i <;> rfl
  constructor
  · apply Equiv.ext
    intro i
    fin_cases i <;> rfl
  · apply Equiv.ext
    intro i
    fin_cases i <;> rfl

theorem degreeTenModels_swapYZClosed :
    SwapYZClosedModels degreeTenModels := by
  intro target htarget
  simp [degreeTenModels] at htarget
  subst target
  exact ⟨model10, by simp [degreeTenModels], degreeTenSwapRelabelling,
    degreeTenSwapRelabelling_spec⟩

private theorem degreeTen_normalTwo_terminalBlocks
    (i : Fin 15) (state : InvolutionFrontierState 10)
    (hstate : state ∈ degreeTenNormalTwoFrontierBlocks i) :
    state.remaining = [] := by
  have hall : (degreeTenNormalTwoFrontierBlocks i).all
      (fun s => decide (s.remaining = [])) = true := by
    fin_cases i <;> rfl
  exact of_decide_eq_true ((List.all_eq_true.mp hall) state hstate)

private theorem degreeTen_normalTwo_terminalUpperCells
    (i j : Fin 15) (hij : i.val ≤ j.val) :
    checkNormalFormTerminalStateListsBalanced 0 normalTenTwo
      (degreeTenNormalTwoFrontierBlocks i)
      (degreeTenNormalTwoFrontierBlocks j) degreeTenModels = true := by
  fin_cases i
  · exact degreeTen_normalTwo_terminalUpperRow_0 j hij
  · exact degreeTen_normalTwo_terminalUpperRow_1 j hij
  · exact degreeTen_normalTwo_terminalUpperRow_2 j hij
  · exact degreeTen_normalTwo_terminalUpperRow_3 j hij
  · exact degreeTen_normalTwo_terminalUpperRow_4 j hij
  · exact degreeTen_normalTwo_terminalUpperRow_5 j hij
  · exact degreeTen_normalTwo_terminalUpperRow_6 j hij
  · exact degreeTen_normalTwo_terminalUpperRow_7 j hij
  · exact degreeTen_normalTwo_terminalUpperRow_8 j hij
  · exact degreeTen_normalTwo_terminalUpperRow_9 j hij
  · exact degreeTen_normalTwo_terminalUpperRow_10 j hij
  · exact degreeTen_normalTwo_terminalUpperRow_11 j hij
  · exact degreeTen_normalTwo_terminalUpperRow_12 j hij
  · exact degreeTen_normalTwo_terminalUpperRow_13 j hij
  · exact degreeTen_normalTwo_terminalUpperRow_14 j hij

theorem degreeTen_normalTwo_terminalUpperGrid_outcome
    (y z : Equiv.Perm (Fin 10))
    (hy : y ∈ compatibleInvolutions normalTenTwo)
    (hz : z ∈ compatibleInvolutions normalTenTwo)
    (hyz : (y * z) ^ 3 = 1) :
    NormalFormLogicalOutcome ⟨normalTenTwo, y, z⟩ degreeTenModels := by
  apply normalFormLogicalOutcome_of_balancedTerminalFrontierUpperBlockGrid
    0 normalTenTwo degreeTenModels degreeTenModels_swapYZClosed
      (compatibleInvolutionFrontierStates 10 normalTenTwo)
      15 degreeTenNormalTwoFrontierBlocks
      degreeTen_normalTwo_frontierBlocks_cover
      degreeTen_normalTwo_terminalBlocks
      degreeTen_normalTwo_terminalUpperCells y z
  · simpa only [compatibleInvolutionFrontierStates_flatMap] using hy
  · simpa only [compatibleInvolutionFrontierStates_flatMap] using hz
  · exact hyz

end

end Submission.Section7LowIndexSearch
