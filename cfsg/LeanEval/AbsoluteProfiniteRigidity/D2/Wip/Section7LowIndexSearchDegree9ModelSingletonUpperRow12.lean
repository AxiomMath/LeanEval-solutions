module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexCycleCentralizerRelabelling
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonData

@[expose] public section

namespace Submission.Section7LowIndexSearch

open Submission.Section7LowIndexModels

noncomputable section

theorem degreeNine_model_singletonUpperCell_12_12 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨12, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨12, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_12_13 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨12, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨13, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_12_14 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨12, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨14, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_12_15 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨12, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨15, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_12_16 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨12, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨16, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_12_17 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨12, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨17, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_12_18 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨12, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨18, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_12_19 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨12, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨19, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_12_20 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨12, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨20, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_12_21 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨12, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨21, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_12_22 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨12, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨22, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_12_23 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨12, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨23, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_12_24 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨12, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨24, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_12_25 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨12, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨25, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_12_26 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨12, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨26, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_12_27 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨12, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨27, by omega⟩) = true := by
  rfl
theorem degreeNine_model_singletonUpperRow_12
    (j : Fin 28) (h : 12 ≤ j.val) :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨12, by omega⟩)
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
  · exact degreeNine_model_singletonUpperCell_12_12
  · exact degreeNine_model_singletonUpperCell_12_13
  · exact degreeNine_model_singletonUpperCell_12_14
  · exact degreeNine_model_singletonUpperCell_12_15
  · exact degreeNine_model_singletonUpperCell_12_16
  · exact degreeNine_model_singletonUpperCell_12_17
  · exact degreeNine_model_singletonUpperCell_12_18
  · exact degreeNine_model_singletonUpperCell_12_19
  · exact degreeNine_model_singletonUpperCell_12_20
  · exact degreeNine_model_singletonUpperCell_12_21
  · exact degreeNine_model_singletonUpperCell_12_22
  · exact degreeNine_model_singletonUpperCell_12_23
  · exact degreeNine_model_singletonUpperCell_12_24
  · exact degreeNine_model_singletonUpperCell_12_25
  · exact degreeNine_model_singletonUpperCell_12_26
  · exact degreeNine_model_singletonUpperCell_12_27

end

end Submission.Section7LowIndexSearch
