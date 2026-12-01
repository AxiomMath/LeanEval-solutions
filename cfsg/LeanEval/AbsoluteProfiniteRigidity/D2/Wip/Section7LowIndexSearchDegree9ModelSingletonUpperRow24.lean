module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexCycleCentralizerRelabelling
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonData

@[expose] public section

namespace Submission.Section7LowIndexSearch

open Submission.Section7LowIndexModels

noncomputable section

theorem degreeNine_model_singletonUpperCell_24_24 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨24, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨24, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_24_25 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨24, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨25, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_24_26 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨24, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨26, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_24_27 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨24, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨27, by omega⟩) = true := by
  rfl
theorem degreeNine_model_singletonUpperRow_24
    (j : Fin 28) (h : 24 ≤ j.val) :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨24, by omega⟩)
      (degreeNineModelSingletonBlocks j) = true := by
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
  · simp at h
  · simp at h
  · exact degreeNine_model_singletonUpperCell_24_24
  · exact degreeNine_model_singletonUpperCell_24_25
  · exact degreeNine_model_singletonUpperCell_24_26
  · exact degreeNine_model_singletonUpperCell_24_27

end

end Submission.Section7LowIndexSearch
