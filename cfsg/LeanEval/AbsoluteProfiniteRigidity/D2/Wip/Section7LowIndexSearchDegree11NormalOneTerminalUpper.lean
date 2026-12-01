module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexCheckedSwapClosure
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree11NormalOneTerminalUpperRow00
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree11NormalOneTerminalUpperRow01
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree11NormalOneTerminalUpperRow02
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree11NormalOneTerminalUpperRow03

@[expose] public section

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

private theorem degreeEleven_normalOne_terminalUpperCells
    (i j : Fin 4) (hij : i.val ≤ j.val) :
    checkNormalFormTerminalStateListsBalanced 0 normalElevenOne
      (degreeElevenNormalOneFrontierBlocks i)
      (degreeElevenNormalOneFrontierBlocks j) degreeElevenModels = true := by
  fin_cases i
  · exact degreeEleven_normalOne_terminalUpperRow_0 j hij
  · exact degreeEleven_normalOne_terminalUpperRow_1 j hij
  · exact degreeEleven_normalOne_terminalUpperRow_2 j hij
  · exact degreeEleven_normalOne_terminalUpperRow_3 j hij

theorem degreeEleven_normalOne_terminalUpperGrid_outcome
    (y z : Equiv.Perm (Fin 11))
    (hy : y ∈ compatibleInvolutions normalElevenOne)
    (hz : z ∈ compatibleInvolutions normalElevenOne)
    (hyz : (y * z) ^ 3 = 1) :
    NormalFormLogicalOutcome ⟨normalElevenOne, y, z⟩ degreeElevenModels := by
  apply normalFormLogicalOutcome_of_balancedTerminalFrontierUpperBlockGrid
    0 normalElevenOne degreeElevenModels degreeElevenModels_swapYZClosed
      (compatibleInvolutionFrontierStates 11 normalElevenOne)
      4 degreeElevenNormalOneFrontierBlocks
      degreeEleven_normalOne_frontierBlocks_cover
      degreeEleven_normalOne_frontierBlocks_terminal
      degreeEleven_normalOne_terminalUpperCells y z
  · simpa only [compatibleInvolutionFrontierStates_flatMap] using hy
  · simpa only [compatibleInvolutionFrontierStates_flatMap] using hz
  · exact hyz

end

end Submission.Section7LowIndexSearch
