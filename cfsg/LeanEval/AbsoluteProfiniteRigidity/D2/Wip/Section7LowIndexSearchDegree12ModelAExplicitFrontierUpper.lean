module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexDegree12SwapSymmetry
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow00
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow01
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow02
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow03
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow04
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow05
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow06
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow07
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow08
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow09
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow10
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow11
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow12
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow13
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow14
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow15
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow16
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow17
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow18
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow19
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow20
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow21
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow22
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow23
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow24
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow25
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow26
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow27
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow28
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow29
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow30
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow31
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow32
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow33
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow34
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow35
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow36
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow37
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpperRow38

@[expose] public section

/-! Assembly of the size-16 explicit upper grid for model A. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

private theorem degreeTwelve_modelA_explicitUpperCells
    (i j : Fin 39) (hij : i.val ≤ j.val) :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      (degreeTwelveModelAFrontierBlocks i)
      (degreeTwelveModelAFrontierBlocks j) = true := by
  fin_cases i
  · exact degreeTwelve_modelA_explicitUpperRow_0 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_1 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_2 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_3 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_4 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_5 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_6 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_7 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_8 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_9 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_10 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_11 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_12 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_13 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_14 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_15 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_16 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_17 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_18 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_19 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_20 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_21 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_22 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_23 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_24 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_25 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_26 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_27 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_28 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_29 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_30 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_31 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_32 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_33 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_34 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_35 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_36 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_37 j hij
  · exact degreeTwelve_modelA_explicitUpperRow_38 j hij

private theorem degreeTwelve_modelA_explicitFrontierBlocks_terminal
    (i : Fin 39) (state : InvolutionFrontierState 12)
    (hstate : state ∈ degreeTwelveModelAFrontierBlocks i) :
    state.remaining = [] := by
  have hall : (degreeTwelveModelAFrontierBlocks i).all
      (fun s ↦ decide (s.remaining = [])) = true := by
    fin_cases i <;> rfl
  exact of_decide_eq_true ((List.all_eq_true.mp hall) state hstate)

theorem degreeTwelve_modelA_explicitUpperGrid_outcome
    (y z : Equiv.Perm (Fin 12))
    (hy : y ∈ compatibleInvolutions model12A.x)
    (hz : z ∈ compatibleInvolutions model12A.x)
    (hyz : (y * z) ^ 3 = 1) :
    NormalFormLogicalOutcome ⟨model12A.x, y, z⟩
      degreeTwelveModels := by
  apply normalFormLogicalOutcome_of_terminalExplicitOutcomeUpperBlockGrid
      model12A.x degreeTwelveModels degreeTwelveModels_swapYZClosed
      (compatibleInvolutionFrontierStates 12 model12A.x)
      39 degreeTwelveModelAFrontierBlocks
      degreeTwelve_modelA_frontierBlocks_cover
      degreeTwelve_modelA_explicitFrontierBlocks_terminal
      (checkedOutcomeDegreeTwelveA 0)
      (normalFormLogicalOutcome_of_checkedOutcomeDegreeTwelveA 0)
      degreeTwelve_modelA_explicitUpperCells y z
  · simpa only [compatibleInvolutionFrontierStates_flatMap] using hy
  · simpa only [compatibleInvolutionFrontierStates_flatMap] using hz
  · exact hyz

end

end Submission.Section7LowIndexSearch
