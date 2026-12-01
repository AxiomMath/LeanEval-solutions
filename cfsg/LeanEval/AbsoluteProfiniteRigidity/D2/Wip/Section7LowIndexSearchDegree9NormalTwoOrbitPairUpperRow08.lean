module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9NormalTwoShallowData
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexOrbitPairNormalForm

@[expose] public section

namespace Submission.Section7LowIndexSearch

open Submission.Section7LowIndexModels

noncomputable section

theorem degreeNine_normalTwo_orbitPairUpperCell_8_8 :
    checkNormalFormRowsOrbitPair 0 normalNineTwo
      (degreeNineNormalTwoShallowBlocks ⟨8, by omega⟩)
      (degreeNineNormalTwoShallowBlocks ⟨8, by omega⟩)
      degreeNineModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalNineTwo _ _ degreeNineModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalNineTwo _ _ degreeNineModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalNineTwo _ _ degreeNineModels 1 1 <;> decide +kernel

theorem degreeNine_normalTwo_orbitPairUpperCell_8_9 :
    checkNormalFormRowsOrbitPair 0 normalNineTwo
      (degreeNineNormalTwoShallowBlocks ⟨8, by omega⟩)
      (degreeNineNormalTwoShallowBlocks ⟨9, by omega⟩)
      degreeNineModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalNineTwo _ _ degreeNineModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalNineTwo _ _ degreeNineModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalNineTwo _ _ degreeNineModels 1 1 <;> decide +kernel

theorem degreeNine_normalTwo_orbitPairUpperCell_8_10 :
    checkNormalFormRowsOrbitPair 0 normalNineTwo
      (degreeNineNormalTwoShallowBlocks ⟨8, by omega⟩)
      (degreeNineNormalTwoShallowBlocks ⟨10, by omega⟩)
      degreeNineModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalNineTwo _ _ degreeNineModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalNineTwo _ _ degreeNineModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalNineTwo _ _ degreeNineModels 1 1 <;> decide +kernel

theorem degreeNine_normalTwo_orbitPairUpperCell_8_11 :
    checkNormalFormRowsOrbitPair 0 normalNineTwo
      (degreeNineNormalTwoShallowBlocks ⟨8, by omega⟩)
      (degreeNineNormalTwoShallowBlocks ⟨11, by omega⟩)
      degreeNineModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalNineTwo _ _ degreeNineModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalNineTwo _ _ degreeNineModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalNineTwo _ _ degreeNineModels 1 1 <;> decide +kernel

theorem degreeNine_normalTwo_orbitPairUpperCell_8_12 :
    checkNormalFormRowsOrbitPair 0 normalNineTwo
      (degreeNineNormalTwoShallowBlocks ⟨8, by omega⟩)
      (degreeNineNormalTwoShallowBlocks ⟨12, by omega⟩)
      degreeNineModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalNineTwo _ _ degreeNineModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalNineTwo _ _ degreeNineModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalNineTwo _ _ degreeNineModels 1 1 <;> decide +kernel

theorem degreeNine_normalTwo_orbitPairUpperCell_8_13 :
    checkNormalFormRowsOrbitPair 0 normalNineTwo
      (degreeNineNormalTwoShallowBlocks ⟨8, by omega⟩)
      (degreeNineNormalTwoShallowBlocks ⟨13, by omega⟩)
      degreeNineModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalNineTwo _ _ degreeNineModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalNineTwo _ _ degreeNineModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalNineTwo _ _ degreeNineModels 1 1 <;> decide +kernel

theorem degreeNine_normalTwo_orbitPairUpperRow_8
    (j : Fin 14) (h : 8 ≤ j.val) :
    checkNormalFormRowsOrbitPair 0 normalNineTwo
      (degreeNineNormalTwoShallowBlocks ⟨8, by omega⟩)
      (degreeNineNormalTwoShallowBlocks j) degreeNineModels = true := by
  fin_cases j
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · exact degreeNine_normalTwo_orbitPairUpperCell_8_8
  · exact degreeNine_normalTwo_orbitPairUpperCell_8_9
  · exact degreeNine_normalTwo_orbitPairUpperCell_8_10
  · exact degreeNine_normalTwo_orbitPairUpperCell_8_11
  · exact degreeNine_normalTwo_orbitPairUpperCell_8_12
  · exact degreeNine_normalTwo_orbitPairUpperCell_8_13

end

end Submission.Section7LowIndexSearch

