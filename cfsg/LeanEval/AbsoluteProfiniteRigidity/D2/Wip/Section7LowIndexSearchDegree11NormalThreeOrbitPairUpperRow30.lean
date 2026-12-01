module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree11NormalThreeShallowData
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexOrbitPairNormalForm

@[expose] public section

namespace Submission.Section7LowIndexSearch

open Submission.Section7LowIndexModels

noncomputable section

theorem degreeEleven_normalThree_orbitPairUpperCell_30_30 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨30, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨30, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_30_31 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨30, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨31, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_30_32 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨30, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨32, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_30_33 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨30, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨33, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_30_34 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨30, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨34, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperRow_30
    (j : Fin 35) (h : 30 ≤ j.val) :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨30, by omega⟩)
      (degreeElevenThreeShallowBlocks j) degreeElevenModels = true := by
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
  · exact degreeEleven_normalThree_orbitPairUpperCell_30_30
  · exact degreeEleven_normalThree_orbitPairUpperCell_30_31
  · exact degreeEleven_normalThree_orbitPairUpperCell_30_32
  · exact degreeEleven_normalThree_orbitPairUpperCell_30_33
  · exact degreeEleven_normalThree_orbitPairUpperCell_30_34

end

end Submission.Section7LowIndexSearch
