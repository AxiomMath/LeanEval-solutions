module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexCycleCentralizerRelabelling
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelSingletonData

@[expose] public section

namespace Submission.Section7LowIndexSearch

open Submission.Section7LowIndexModels

noncomputable section

theorem degreeNine_model_singletonUpperCell_11_11 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨11, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨11, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_11_12 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨11, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨12, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_11_13 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨11, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨13, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_11_14 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨11, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨14, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_11_15 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨11, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨15, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_11_16 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨11, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨16, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_11_17 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨11, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨17, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_11_18 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨11, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨18, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_11_19 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨11, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨19, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_11_20 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨11, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨20, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_11_21 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨11, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨21, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_11_22 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨11, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨22, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_11_23 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨11, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨23, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_11_24 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨11, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨24, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_11_25 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨11, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨25, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_11_26 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨11, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨26, by omega⟩) = true := by
  rfl

theorem degreeNine_model_singletonUpperCell_11_27 :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨11, by omega⟩)
      (degreeNineModelSingletonBlocks ⟨27, by omega⟩) = true := by
  rfl
theorem degreeNine_model_singletonUpperRow_11
    (j : Fin 28) (h : 11 ≤ j.val) :
    checkNormalFormRowsDegreeNineCentralizer 0 model9.x
      (degreeNineModelSingletonBlocks ⟨11, by omega⟩)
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
  · exact degreeNine_model_singletonUpperCell_11_11
  · exact degreeNine_model_singletonUpperCell_11_12
  · exact degreeNine_model_singletonUpperCell_11_13
  · exact degreeNine_model_singletonUpperCell_11_14
  · exact degreeNine_model_singletonUpperCell_11_15
  · exact degreeNine_model_singletonUpperCell_11_16
  · exact degreeNine_model_singletonUpperCell_11_17
  · exact degreeNine_model_singletonUpperCell_11_18
  · exact degreeNine_model_singletonUpperCell_11_19
  · exact degreeNine_model_singletonUpperCell_11_20
  · exact degreeNine_model_singletonUpperCell_11_21
  · exact degreeNine_model_singletonUpperCell_11_22
  · exact degreeNine_model_singletonUpperCell_11_23
  · exact degreeNine_model_singletonUpperCell_11_24
  · exact degreeNine_model_singletonUpperCell_11_25
  · exact degreeNine_model_singletonUpperCell_11_26
  · exact degreeNine_model_singletonUpperCell_11_27

end

end Submission.Section7LowIndexSearch
