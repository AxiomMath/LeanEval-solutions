module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexCheckedSwapClosure
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9NormalTwoOrbitPairUpperRow00
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9NormalTwoOrbitPairUpperRow01
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9NormalTwoOrbitPairUpperRow02
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9NormalTwoOrbitPairUpperRow03
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9NormalTwoOrbitPairUpperRow04
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9NormalTwoOrbitPairUpperRow05
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9NormalTwoOrbitPairUpperRow06
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9NormalTwoOrbitPairUpperRow07
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9NormalTwoOrbitPairUpperRow08
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9NormalTwoOrbitPairUpperRow09
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9NormalTwoOrbitPairUpperRow10
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9NormalTwoOrbitPairUpperRow11
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9NormalTwoOrbitPairUpperRow12
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9NormalTwoOrbitPairUpperRow13

@[expose] public section

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

private theorem degreeNine_normalTwo_orbitPairUpperCells
    (i j : Fin 14) (hij : i.val ≤ j.val) :
    checkNormalFormRowsOrbitPair 0 normalNineTwo
      (degreeNineNormalTwoShallowBlocks i) (degreeNineNormalTwoShallowBlocks j) degreeNineModels = true := by
  fin_cases i
  · exact degreeNine_normalTwo_orbitPairUpperRow_0 j hij
  · exact degreeNine_normalTwo_orbitPairUpperRow_1 j hij
  · exact degreeNine_normalTwo_orbitPairUpperRow_2 j hij
  · exact degreeNine_normalTwo_orbitPairUpperRow_3 j hij
  · exact degreeNine_normalTwo_orbitPairUpperRow_4 j hij
  · exact degreeNine_normalTwo_orbitPairUpperRow_5 j hij
  · exact degreeNine_normalTwo_orbitPairUpperRow_6 j hij
  · exact degreeNine_normalTwo_orbitPairUpperRow_7 j hij
  · exact degreeNine_normalTwo_orbitPairUpperRow_8 j hij
  · exact degreeNine_normalTwo_orbitPairUpperRow_9 j hij
  · exact degreeNine_normalTwo_orbitPairUpperRow_10 j hij
  · exact degreeNine_normalTwo_orbitPairUpperRow_11 j hij
  · exact degreeNine_normalTwo_orbitPairUpperRow_12 j hij
  · exact degreeNine_normalTwo_orbitPairUpperRow_13 j hij

theorem degreeNine_normalTwo_orbitPairUpperGrid_outcome
    (y z : Equiv.Perm (Fin 9))
    (hy : y ∈ compatibleInvolutions normalNineTwo)
    (hz : z ∈ compatibleInvolutions normalNineTwo)
    (hyz : (y * z) ^ 3 = 1) :
    NormalFormLogicalOutcome ⟨normalNineTwo, y, z⟩ degreeNineModels := by
  exact normalFormLogicalOutcome_of_orbitPairUpperBlockGrid
    0 normalNineTwo degreeNineModels degreeNineModels_swapYZClosed
      14 degreeNineNormalTwoShallowBlocks degreeNine_normalTwo_shallowBlocks_cover
      degreeNine_normalTwo_orbitPairUpperCells y z hy hz hyz

end

end Submission.Section7LowIndexSearch
