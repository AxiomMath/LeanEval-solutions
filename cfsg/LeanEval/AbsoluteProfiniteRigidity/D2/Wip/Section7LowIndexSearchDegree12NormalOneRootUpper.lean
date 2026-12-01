module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexDegree12SwapSymmetry
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12NormalOneRootUpperRow00
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12NormalOneRootUpperRow01
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12NormalOneRootUpperRow02
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12NormalOneRootUpperRow03
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12NormalOneRootUpperRow04
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12NormalOneRootUpperRow05
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12NormalOneRootUpperRow06
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12NormalOneRootUpperRow07
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12NormalOneRootUpperRow08
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12NormalOneRootUpperRow09
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12NormalOneRootUpperRow10
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12NormalOneRootUpperRow11
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12NormalOneRootUpperRow12

@[expose] public section

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

private theorem degreeTwelve_normalOne_rootUpperCells
    (i j : Fin 13) (hij : i.val ≤ j.val) :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks i)
      (degreeTwelveNormalOneRootCandidateBlocks j)
      degreeTwelveModels = true := by
  fin_cases i
  · exact degreeTwelve_normalOne_rootUpperRow_0 j hij
  · exact degreeTwelve_normalOne_rootUpperRow_1 j hij
  · exact degreeTwelve_normalOne_rootUpperRow_2 j hij
  · exact degreeTwelve_normalOne_rootUpperRow_3 j hij
  · exact degreeTwelve_normalOne_rootUpperRow_4 j hij
  · exact degreeTwelve_normalOne_rootUpperRow_5 j hij
  · exact degreeTwelve_normalOne_rootUpperRow_6 j hij
  · exact degreeTwelve_normalOne_rootUpperRow_7 j hij
  · exact degreeTwelve_normalOne_rootUpperRow_8 j hij
  · exact degreeTwelve_normalOne_rootUpperRow_9 j hij
  · exact degreeTwelve_normalOne_rootUpperRow_10 j hij
  · exact degreeTwelve_normalOne_rootUpperRow_11 j hij
  · exact degreeTwelve_normalOne_rootUpperRow_12 j hij

theorem degreeTwelve_normalOne_rootUpperGrid_outcome
    (y z : Equiv.Perm (Fin 12))
    (hy : y ∈ compatibleInvolutions normalTwelveOne)
    (hz : z ∈ compatibleInvolutions normalTwelveOne)
    (hyz : (y * z) ^ 3 = 1) :
    NormalFormLogicalOutcome ⟨normalTwelveOne, y, z⟩ degreeTwelveModels := by
  exact normalFormLogicalOutcome_of_orbitPairUpperBlockGrid
    0 normalTwelveOne degreeTwelveModels degreeTwelveModels_swapYZClosed
      13 degreeTwelveNormalOneRootCandidateBlocks
      degreeTwelve_normalOne_rootCandidateBlocks_cover
      degreeTwelve_normalOne_rootUpperCells y z hy hz hyz

end

end Submission.Section7LowIndexSearch

