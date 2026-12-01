module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9NormalTwoShallowData
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexOrbitPairNormalForm

@[expose] public section

namespace Submission.Section7LowIndexSearch

open Submission.Section7LowIndexModels

noncomputable section

theorem degreeNine_normalTwo_orbitPairUpperCell_3_3 :
    checkNormalFormRowsOrbitPair 0 normalNineTwo
      (degreeNineNormalTwoShallowBlocks ⟨3, by omega⟩)
      (degreeNineNormalTwoShallowBlocks ⟨3, by omega⟩)
      degreeNineModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalNineTwo _ _ degreeNineModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalNineTwo _ _ degreeNineModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalNineTwo _ _ degreeNineModels 1 1 <;> decide +kernel

theorem degreeNine_normalTwo_orbitPairUpperCell_3_4 :
    checkNormalFormRowsOrbitPair 0 normalNineTwo
      (degreeNineNormalTwoShallowBlocks ⟨3, by omega⟩)
      (degreeNineNormalTwoShallowBlocks ⟨4, by omega⟩)
      degreeNineModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalNineTwo _ _ degreeNineModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalNineTwo _ _ degreeNineModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalNineTwo _ _ degreeNineModels 1 1 <;> decide +kernel

theorem degreeNine_normalTwo_orbitPairUpperCell_3_5 :
    checkNormalFormRowsOrbitPair 0 normalNineTwo
      (degreeNineNormalTwoShallowBlocks ⟨3, by omega⟩)
      (degreeNineNormalTwoShallowBlocks ⟨5, by omega⟩)
      degreeNineModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalNineTwo _ _ degreeNineModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalNineTwo _ _ degreeNineModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalNineTwo _ _ degreeNineModels 1 1 <;> decide +kernel

theorem degreeNine_normalTwo_orbitPairUpperCell_3_6 :
    checkNormalFormRowsOrbitPair 0 normalNineTwo
      (degreeNineNormalTwoShallowBlocks ⟨3, by omega⟩)
      (degreeNineNormalTwoShallowBlocks ⟨6, by omega⟩)
      degreeNineModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalNineTwo _ _ degreeNineModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalNineTwo _ _ degreeNineModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalNineTwo _ _ degreeNineModels 1 1 <;> decide +kernel

theorem degreeNine_normalTwo_orbitPairUpperCell_3_7 :
    checkNormalFormRowsOrbitPair 0 normalNineTwo
      (degreeNineNormalTwoShallowBlocks ⟨3, by omega⟩)
      (degreeNineNormalTwoShallowBlocks ⟨7, by omega⟩)
      degreeNineModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalNineTwo _ _ degreeNineModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalNineTwo _ _ degreeNineModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalNineTwo _ _ degreeNineModels 1 1 <;> decide +kernel

theorem degreeNine_normalTwo_orbitPairUpperCell_3_8 :
    checkNormalFormRowsOrbitPair 0 normalNineTwo
      (degreeNineNormalTwoShallowBlocks ⟨3, by omega⟩)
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

theorem degreeNine_normalTwo_orbitPairUpperCell_3_9 :
    checkNormalFormRowsOrbitPair 0 normalNineTwo
      (degreeNineNormalTwoShallowBlocks ⟨3, by omega⟩)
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

theorem degreeNine_normalTwo_orbitPairUpperCell_3_10 :
    checkNormalFormRowsOrbitPair 0 normalNineTwo
      (degreeNineNormalTwoShallowBlocks ⟨3, by omega⟩)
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

theorem degreeNine_normalTwo_orbitPairUpperCell_3_11 :
    checkNormalFormRowsOrbitPair 0 normalNineTwo
      (degreeNineNormalTwoShallowBlocks ⟨3, by omega⟩)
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

theorem degreeNine_normalTwo_orbitPairUpperCell_3_12 :
    checkNormalFormRowsOrbitPair 0 normalNineTwo
      (degreeNineNormalTwoShallowBlocks ⟨3, by omega⟩)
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

theorem degreeNine_normalTwo_orbitPairUpperCell_3_13 :
    checkNormalFormRowsOrbitPair 0 normalNineTwo
      (degreeNineNormalTwoShallowBlocks ⟨3, by omega⟩)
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

theorem degreeNine_normalTwo_orbitPairUpperRow_3
    (j : Fin 14) (h : 3 ≤ j.val) :
    checkNormalFormRowsOrbitPair 0 normalNineTwo
      (degreeNineNormalTwoShallowBlocks ⟨3, by omega⟩)
      (degreeNineNormalTwoShallowBlocks j) degreeNineModels = true := by
  fin_cases j
  · simp at h
  · simp at h
  · simp at h
  · exact degreeNine_normalTwo_orbitPairUpperCell_3_3
  · exact degreeNine_normalTwo_orbitPairUpperCell_3_4
  · exact degreeNine_normalTwo_orbitPairUpperCell_3_5
  · exact degreeNine_normalTwo_orbitPairUpperCell_3_6
  · exact degreeNine_normalTwo_orbitPairUpperCell_3_7
  · exact degreeNine_normalTwo_orbitPairUpperCell_3_8
  · exact degreeNine_normalTwo_orbitPairUpperCell_3_9
  · exact degreeNine_normalTwo_orbitPairUpperCell_3_10
  · exact degreeNine_normalTwo_orbitPairUpperCell_3_11
  · exact degreeNine_normalTwo_orbitPairUpperCell_3_12
  · exact degreeNine_normalTwo_orbitPairUpperCell_3_13

end

end Submission.Section7LowIndexSearch

