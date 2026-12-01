module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexDegree12SwapSymmetry
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpperRow00
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpperRow01
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpperRow02
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpperRow03
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpperRow04
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpperRow05
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpperRow06
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpperRow07
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpperRow08
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpperRow09
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpperRow10
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpperRow11
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpperRow12
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpperRow13
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpperRow14
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpperRow15
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpperRow16
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpperRow17
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpperRow18
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpperRow19
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpperRow20
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpperRow21
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpperRow22
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpperRow23
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpperRow24
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpperRow25
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpperRow26
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpperRow27
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpperRow28

@[expose] public section

/-! Assembly of the size-16 explicit upper grid for model B. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

private theorem degreeTwelve_modelB_explicitUpperCells
    (i j : Fin 29) (hij : i.val ≤ j.val) :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (degreeTwelveModelBFrontierBlocks i)
      (degreeTwelveModelBFrontierBlocks j) = true := by
  fin_cases i
  · exact degreeTwelve_modelB_explicitUpperRow_0 j hij
  · exact degreeTwelve_modelB_explicitUpperRow_1 j hij
  · exact degreeTwelve_modelB_explicitUpperRow_2 j hij
  · exact degreeTwelve_modelB_explicitUpperRow_3 j hij
  · exact degreeTwelve_modelB_explicitUpperRow_4 j hij
  · exact degreeTwelve_modelB_explicitUpperRow_5 j hij
  · exact degreeTwelve_modelB_explicitUpperRow_6 j hij
  · exact degreeTwelve_modelB_explicitUpperRow_7 j hij
  · exact degreeTwelve_modelB_explicitUpperRow_8 j hij
  · exact degreeTwelve_modelB_explicitUpperRow_9 j hij
  · exact degreeTwelve_modelB_explicitUpperRow_10 j hij
  · exact degreeTwelve_modelB_explicitUpperRow_11 j hij
  · exact degreeTwelve_modelB_explicitUpperRow_12 j hij
  · exact degreeTwelve_modelB_explicitUpperRow_13 j hij
  · exact degreeTwelve_modelB_explicitUpperRow_14 j hij
  · exact degreeTwelve_modelB_explicitUpperRow_15 j hij
  · exact degreeTwelve_modelB_explicitUpperRow_16 j hij
  · exact degreeTwelve_modelB_explicitUpperRow_17 j hij
  · exact degreeTwelve_modelB_explicitUpperRow_18 j hij
  · exact degreeTwelve_modelB_explicitUpperRow_19 j hij
  · exact degreeTwelve_modelB_explicitUpperRow_20 j hij
  · exact degreeTwelve_modelB_explicitUpperRow_21 j hij
  · exact degreeTwelve_modelB_explicitUpperRow_22 j hij
  · exact degreeTwelve_modelB_explicitUpperRow_23 j hij
  · exact degreeTwelve_modelB_explicitUpperRow_24 j hij
  · exact degreeTwelve_modelB_explicitUpperRow_25 j hij
  · exact degreeTwelve_modelB_explicitUpperRow_26 j hij
  · exact degreeTwelve_modelB_explicitUpperRow_27 j hij
  · exact degreeTwelve_modelB_explicitUpperRow_28 j hij

private theorem degreeTwelve_modelB_explicitFrontierBlocks_terminal
    (i : Fin 29) (state : InvolutionFrontierState 12)
    (hstate : state ∈ degreeTwelveModelBFrontierBlocks i) :
    state.remaining = [] := by
  have hall : (degreeTwelveModelBFrontierBlocks i).all
      (fun s ↦ decide (s.remaining = [])) = true := by
    fin_cases i <;> rfl
  exact of_decide_eq_true ((List.all_eq_true.mp hall) state hstate)

theorem degreeTwelve_modelB_explicitUpperGrid_outcome
    (y z : Equiv.Perm (Fin 12))
    (hy : y ∈ compatibleInvolutions model12B.x)
    (hz : z ∈ compatibleInvolutions model12B.x)
    (hyz : (y * z) ^ 3 = 1) :
    NormalFormLogicalOutcome ⟨model12B.x, y, z⟩
      degreeTwelveModels := by
  apply normalFormLogicalOutcome_of_terminalExplicitOutcomeUpperBlockGrid
      model12B.x degreeTwelveModels degreeTwelveModels_swapYZClosed
      (compatibleInvolutionFrontierStates 12 model12B.x)
      29 degreeTwelveModelBFrontierBlocks
      degreeTwelve_modelB_frontierBlocks_cover
      degreeTwelve_modelB_explicitFrontierBlocks_terminal
      (checkedOutcomeDegreeTwelveB 0)
      (normalFormLogicalOutcome_of_checkedOutcomeDegreeTwelveB 0)
      degreeTwelve_modelB_explicitUpperCells y z
  · simpa only [compatibleInvolutionFrontierStates_flatMap] using hy
  · simpa only [compatibleInvolutionFrontierStates_flatMap] using hz
  · exact hyz

end

end Submission.Section7LowIndexSearch
