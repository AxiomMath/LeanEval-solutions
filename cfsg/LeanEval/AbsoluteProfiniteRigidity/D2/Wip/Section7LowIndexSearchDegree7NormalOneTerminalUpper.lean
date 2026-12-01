module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexCheckedSwapClosure
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree7NormalOneTerminalUpperRow00
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree7NormalOneTerminalUpperRow01

@[expose] public section

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

private theorem degreeSeven_normalOne_terminalUpperCells
    (i j : Fin 2) (hij : i.val ≤ j.val) :
    checkNormalFormTerminalStateListsBalanced 0 normalSevenOne
      (degreeSevenNormalOneFrontierBlocks i)
      (degreeSevenNormalOneFrontierBlocks j) degreeSevenModels = true := by
  fin_cases i
  · exact degreeSeven_normalOne_terminalUpperRow_0 j hij
  · exact degreeSeven_normalOne_terminalUpperRow_1 j hij

theorem degreeSeven_normalOne_terminalUpperGrid_outcome
    (y z : Equiv.Perm (Fin 7))
    (hy : y ∈ compatibleInvolutions normalSevenOne)
    (hz : z ∈ compatibleInvolutions normalSevenOne)
    (hyz : (y * z) ^ 3 = 1) :
    NormalFormLogicalOutcome ⟨normalSevenOne, y, z⟩ degreeSevenModels := by
  apply normalFormLogicalOutcome_of_balancedTerminalFrontierUpperBlockGrid
    0 normalSevenOne degreeSevenModels degreeSevenModels_swapYZClosed
      (compatibleInvolutionFrontierStates 7 normalSevenOne)
      2 degreeSevenNormalOneFrontierBlocks
      degreeSeven_normalOne_frontierBlocks_cover
      degreeSeven_normalOne_frontierBlocks_terminal
      degreeSeven_normalOne_terminalUpperCells y z
  · simpa only [compatibleInvolutionFrontierStates_flatMap] using hy
  · simpa only [compatibleInvolutionFrontierStates_flatMap] using hz
  · exact hyz

end

end Submission.Section7LowIndexSearch

