module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree11NormalTwoShallowData
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexOrbitPairNormalForm

@[expose] public section

namespace Submission.Section7LowIndexSearch

open Submission.Section7LowIndexModels

noncomputable section

theorem degreeEleven_normalTwo_orbitPairUpperCell_37_37 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨37, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨37, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_37_38 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨37, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨38, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_37_39 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨37, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨39, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_37_40 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨37, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨40, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperRow_37
    (j : Fin 41) (h : 37 ≤ j.val) :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨37, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks j) degreeElevenModels = true := by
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
  · exact degreeEleven_normalTwo_orbitPairUpperCell_37_37
  · exact degreeEleven_normalTwo_orbitPairUpperCell_37_38
  · exact degreeEleven_normalTwo_orbitPairUpperCell_37_39
  · exact degreeEleven_normalTwo_orbitPairUpperCell_37_40

end

end Submission.Section7LowIndexSearch
