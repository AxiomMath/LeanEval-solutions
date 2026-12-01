module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree8ModelATerminalUpperCells

@[expose] public section

/-! Assembly of the terminal upper grid for the difficult degree-eight normal form. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

def degreeEightSwapRelabellingA : Equiv.Perm (Fin 8) where
  toFun := ![0, 1, 2, 4, 5, 3, 7, 6]
  invFun := ![0, 1, 2, 5, 3, 4, 7, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def degreeEightSwapRelabellingB : Equiv.Perm (Fin 8) where
  toFun := ![0, 1, 2, 5, 3, 4, 7, 6]
  invFun := ![0, 1, 2, 4, 5, 3, 7, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private theorem degreeEightSwapRelabellingA_spec :
    IsConjugatingRelabelling degreeEightSwapRelabellingA
      (swapYZ model8A) model8B := by
  constructor
  · apply Equiv.ext; intro i; fin_cases i <;> rfl
  constructor
  · apply Equiv.ext; intro i; fin_cases i <;> rfl
  · apply Equiv.ext; intro i; fin_cases i <;> rfl

private theorem degreeEightSwapRelabellingB_spec :
    IsConjugatingRelabelling degreeEightSwapRelabellingB
      (swapYZ model8B) model8A := by
  constructor
  · apply Equiv.ext; intro i; fin_cases i <;> rfl
  constructor
  · apply Equiv.ext; intro i; fin_cases i <;> rfl
  · apply Equiv.ext; intro i; fin_cases i <;> rfl

theorem degreeEightModels_swapYZClosed :
    SwapYZClosedModels degreeEightModels := by
  intro target htarget
  simp [degreeEightModels] at htarget
  rcases htarget with rfl | rfl
  · exact ⟨model8B, by simp [degreeEightModels],
      degreeEightSwapRelabellingA, degreeEightSwapRelabellingA_spec⟩
  · exact ⟨model8A, by simp [degreeEightModels],
      degreeEightSwapRelabellingB, degreeEightSwapRelabellingB_spec⟩

private theorem degreeEight_modelA_terminalUpperCells
    (i j : Fin 5) (hij : i.val ≤ j.val) :
    checkNormalFormTerminalStateListsBalanced 0 model8A.x
      (degreeEightModelAFrontierBlocks i)
      (degreeEightModelAFrontierBlocks j) degreeEightModels = true := by
  fin_cases i <;> fin_cases j
  · exact degreeEight_modelA_terminalUpperCell_0_0
  · exact degreeEight_modelA_terminalUpperCell_0_1
  · exact degreeEight_modelA_terminalUpperCell_0_2
  · exact degreeEight_modelA_terminalUpperCell_0_3
  · exact degreeEight_modelA_terminalUpperCell_0_4
  · simp at hij
  · exact degreeEight_modelA_terminalUpperCell_1_1
  · exact degreeEight_modelA_terminalUpperCell_1_2
  · exact degreeEight_modelA_terminalUpperCell_1_3
  · exact degreeEight_modelA_terminalUpperCell_1_4
  · simp at hij
  · simp at hij
  · exact degreeEight_modelA_terminalUpperCell_2_2
  · exact degreeEight_modelA_terminalUpperCell_2_3
  · exact degreeEight_modelA_terminalUpperCell_2_4
  · simp at hij
  · simp at hij
  · simp at hij
  · exact degreeEight_modelA_terminalUpperCell_3_3
  · exact degreeEight_modelA_terminalUpperCell_3_4
  · simp at hij
  · simp at hij
  · simp at hij
  · simp at hij
  · exact degreeEight_modelA_terminalUpperCell_4_4

theorem degreeEight_modelA_terminalUpperGrid_outcome
    (y z : Equiv.Perm (Fin 8))
    (hy : y ∈ compatibleInvolutions model8A.x)
    (hz : z ∈ compatibleInvolutions model8A.x)
    (hyz : (y * z) ^ 3 = 1) :
    NormalFormLogicalOutcome ⟨model8A.x, y, z⟩ degreeEightModels := by
  apply normalFormLogicalOutcome_of_balancedTerminalFrontierUpperBlockGrid
    0 model8A.x degreeEightModels degreeEightModels_swapYZClosed
      (compatibleInvolutionFrontierStates 8 model8A.x)
      5 degreeEightModelAFrontierBlocks
      degreeEight_modelA_frontierBlocks_cover
      degreeEight_modelA_frontierBlocks_terminal
      degreeEight_modelA_terminalUpperCells y z
  · simpa only [compatibleInvolutionFrontierStates_flatMap] using hy
  · simpa only [compatibleInvolutionFrontierStates_flatMap] using hz
  · exact hyz

end

end Submission.Section7LowIndexSearch
