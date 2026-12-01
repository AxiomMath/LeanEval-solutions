module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexCycleCentralizerRelabelling
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonData

@[expose] public section

namespace Submission.Section7LowIndexSearch

open Submission.Section7LowIndexModels

noncomputable section

theorem degreeNine_model_singletonUpperCell_19_19 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨19, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨19, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_19_20 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨19, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨20, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_19_21 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨19, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨21, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_19_22 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨19, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨22, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_19_23 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨19, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨23, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_19_24 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨19, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨24, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_19_25 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨19, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨25, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_19_26 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨19, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨26, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_19_27 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨19, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨27, by omega⟩) = true := by
  rfl
theorem degreeNine_model_singletonUpperRow_19
    (j : Fin 28) (h : 19 ≤ j.val) :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨19, by omega⟩)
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
  · exact degreeNine_model_singletonUpperCell_19_19
  · exact degreeNine_model_singletonUpperCell_19_20
  · exact degreeNine_model_singletonUpperCell_19_21
  · exact degreeNine_model_singletonUpperCell_19_22
  · exact degreeNine_model_singletonUpperCell_19_23
  · exact degreeNine_model_singletonUpperCell_19_24
  · exact degreeNine_model_singletonUpperCell_19_25
  · exact degreeNine_model_singletonUpperCell_19_26
  · exact degreeNine_model_singletonUpperCell_19_27

end

end Submission.Section7LowIndexSearch
