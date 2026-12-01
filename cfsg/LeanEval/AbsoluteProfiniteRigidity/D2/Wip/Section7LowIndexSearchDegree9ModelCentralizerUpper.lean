module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexCycleCentralizerRelabelling
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ExplicitData
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexCheckedSwapClosure
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonUpperRow00
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonUpperRow01
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonUpperRow02
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonUpperRow03
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonUpperRow04
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonUpperRow05
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonUpperRow06
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonUpperRow07
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonUpperRow08
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonUpperRow09
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonUpperRow10
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonUpperRow11
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonUpperRow12
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonUpperRow13
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonUpperRow14
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonUpperRow15
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonUpperRow16
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonUpperRow17
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonUpperRow18
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonUpperRow19
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonUpperRow20
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonUpperRow21
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonUpperRow22
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonUpperRow23
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonUpperRow24
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonUpperRow25
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonUpperRow26
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonUpperRow27

@[expose] public section

/-! Recursion-safe explicit upper grid for the degree-nine model normal form. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

private theorem degreeNine_model_centralizerUpperCells
    (i j : Fin 28) (hij : i.val ≤ j.val) :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks i)
      (degreeNineModelSingletonBlocks j) = true := by
  fin_cases i
  · exact degreeNine_model_singletonUpperRow_0 j hij
  · exact degreeNine_model_singletonUpperRow_1 j hij
  · exact degreeNine_model_singletonUpperRow_2 j hij
  · exact degreeNine_model_singletonUpperRow_3 j hij
  · exact degreeNine_model_singletonUpperRow_4 j hij
  · exact degreeNine_model_singletonUpperRow_5 j hij
  · exact degreeNine_model_singletonUpperRow_6 j hij
  · exact degreeNine_model_singletonUpperRow_7 j hij
  · exact degreeNine_model_singletonUpperRow_8 j hij
  · exact degreeNine_model_singletonUpperRow_9 j hij
  · exact degreeNine_model_singletonUpperRow_10 j hij
  · exact degreeNine_model_singletonUpperRow_11 j hij
  · exact degreeNine_model_singletonUpperRow_12 j hij
  · exact degreeNine_model_singletonUpperRow_13 j hij
  · exact degreeNine_model_singletonUpperRow_14 j hij
  · exact degreeNine_model_singletonUpperRow_15 j hij
  · exact degreeNine_model_singletonUpperRow_16 j hij
  · exact degreeNine_model_singletonUpperRow_17 j hij
  · exact degreeNine_model_singletonUpperRow_18 j hij
  · exact degreeNine_model_singletonUpperRow_19 j hij
  · exact degreeNine_model_singletonUpperRow_20 j hij
  · exact degreeNine_model_singletonUpperRow_21 j hij
  · exact degreeNine_model_singletonUpperRow_22 j hij
  · exact degreeNine_model_singletonUpperRow_23 j hij
  · exact degreeNine_model_singletonUpperRow_24 j hij
  · exact degreeNine_model_singletonUpperRow_25 j hij
  · exact degreeNine_model_singletonUpperRow_26 j hij
  · exact degreeNine_model_singletonUpperRow_27 j hij

theorem degreeNine_model_centralizerUpperGrid_outcome
    (y z : Equiv.Perm (Fin 9))
    (hy : y ∈ compatibleInvolutions model9.x)
    (hz : z ∈ compatibleInvolutions model9.x)
    (hyz : (y * z) ^ 3 = 1) :
    NormalFormLogicalOutcome ⟨model9.x, y, z⟩ degreeNineModels := by
  exact normalFormLogicalOutcome_of_degreeNineCentralizerUpperBlockGrid
    0 model9.x degreeNineModels_swapYZClosed 28
      degreeNineModelSingletonBlocks
      degreeNine_model_singletonBlocks_cover
      degreeNine_model_centralizerUpperCells
      y z hy hz hyz

end

end Submission.Section7LowIndexSearch
