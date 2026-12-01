module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.APRH.HintCore
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBUpperCell11_11
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBUpperCell11_12
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBUpperCell11_13
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBUpperCell11_14
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBUpperCell11_15
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBUpperCell11_16
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBUpperCell11_17
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBUpperCell11_18
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBUpperCell11_19
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBUpperCell11_20
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBUpperCell11_21
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBUpperCell11_22
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBUpperCell11_23
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBUpperCell11_24
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBUpperCell11_25
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBUpperCell11_26
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBUpperCell11_27
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBUpperCell11_28

@[expose] public section

/-! The existing row is assembled from independent cell certificates. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

theorem degreeTwelve_modelB_explicitUpperRow_11
    (j : Fin 29) (h : 11 ≤ j.val) :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) (degreeTwelveModelBFrontierBlocks ⟨11, by omega⟩)
      (degreeTwelveModelBFrontierBlocks j) = true := by
  fin_cases j
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · exact degreeTwelve_modelB_explicitUpperCell_11_11
  · exact degreeTwelve_modelB_explicitUpperCell_11_12
  · exact degreeTwelve_modelB_explicitUpperCell_11_13
  · exact degreeTwelve_modelB_explicitUpperCell_11_14
  · exact degreeTwelve_modelB_explicitUpperCell_11_15
  · exact degreeTwelve_modelB_explicitUpperCell_11_16
  · exact degreeTwelve_modelB_explicitUpperCell_11_17
  · exact degreeTwelve_modelB_explicitUpperCell_11_18
  · exact degreeTwelve_modelB_explicitUpperCell_11_19
  · exact degreeTwelve_modelB_explicitUpperCell_11_20
  · exact degreeTwelve_modelB_explicitUpperCell_11_21
  · exact degreeTwelve_modelB_explicitUpperCell_11_22
  · exact degreeTwelve_modelB_explicitUpperCell_11_23
  · exact degreeTwelve_modelB_explicitUpperCell_11_24
  · exact degreeTwelve_modelB_explicitUpperCell_11_25
  · exact degreeTwelve_modelB_explicitUpperCell_11_26
  · exact degreeTwelve_modelB_explicitUpperCell_11_27
  · exact degreeTwelve_modelB_explicitUpperCell_11_28

end

end Submission.Section7LowIndexSearch
