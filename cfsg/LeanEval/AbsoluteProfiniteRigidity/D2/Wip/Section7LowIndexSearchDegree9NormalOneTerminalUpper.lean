module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexCheckedSwapClosure
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9NormalOneTerminalUpperRow00
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9NormalOneTerminalUpperRow01
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9NormalOneTerminalUpperRow02

@[expose] public section

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

private theorem degreeNine_normalOne_terminalUpperCells
    (i j : Fin 3) (hij : i.val ≤ j.val) :
    checkNormalFormTerminalStateListsBalanced 0 normalNineOne
      (degreeNineNormalOneFrontierBlocks i)
      (degreeNineNormalOneFrontierBlocks j) degreeNineModels = true := by
  fin_cases i
  · exact degreeNine_normalOne_terminalUpperRow_0 j hij
  · exact degreeNine_normalOne_terminalUpperRow_1 j hij
  · exact degreeNine_normalOne_terminalUpperRow_2 j hij

theorem degreeNine_normalOne_terminalUpperGrid_outcome
    (y z : Equiv.Perm (Fin 9))
    (hy : y ∈ compatibleInvolutions normalNineOne)
    (hz : z ∈ compatibleInvolutions normalNineOne)
    (hyz : (y * z) ^ 3 = 1) :
    NormalFormLogicalOutcome ⟨normalNineOne, y, z⟩ degreeNineModels := by
  apply normalFormLogicalOutcome_of_balancedTerminalFrontierUpperBlockGrid
    0 normalNineOne degreeNineModels degreeNineModels_swapYZClosed
      (compatibleInvolutionFrontierStates 9 normalNineOne)
      3 degreeNineNormalOneFrontierBlocks
      degreeNine_normalOne_frontierBlocks_cover
      degreeNine_normalOne_frontierBlocks_terminal
      degreeNine_normalOne_terminalUpperCells y z
  · simpa only [compatibleInvolutionFrontierStates_flatMap] using hy
  · simpa only [compatibleInvolutionFrontierStates_flatMap] using hz
  · exact hyz

end

end Submission.Section7LowIndexSearch

