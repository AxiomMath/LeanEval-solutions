module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree11NormalTwoShallowData
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexOrbitPairNormalForm

@[expose] public section

namespace Submission.Section7LowIndexSearch

open Submission.Section7LowIndexModels

noncomputable section

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_2 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_3 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨3, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_4 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_5 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨5, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_6 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨6, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_7 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨7, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_8 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨8, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_9 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨9, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_10 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨10, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_11 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨11, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_12 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨12, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_13 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨13, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_14 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨14, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_15 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨15, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_16 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨16, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_17 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨17, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_18 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨18, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_19 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨19, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_20 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨20, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_21 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨21, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_22 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨22, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_23 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨23, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_24 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨24, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_25 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨25, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_26 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨26, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_27 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨27, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_28 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨28, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_29 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨29, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_30 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨30, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_31 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨31, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_32 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨32, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_33 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨33, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_34 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨34, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_35 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨35, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_36 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks ⟨36, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenTwo _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenTwo _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenTwo _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_37 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_38 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_39 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_2_40 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperRow_2
    (j : Fin 41) (h : 2 ≤ j.val) :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨2, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks j) degreeElevenModels = true := by
  fin_cases j
  · simp at h
  · simp at h
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_2
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_3
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_4
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_5
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_6
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_7
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_8
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_9
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_10
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_11
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_12
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_13
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_14
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_15
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_16
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_17
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_18
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_19
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_20
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_21
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_22
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_23
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_24
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_25
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_26
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_27
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_28
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_29
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_30
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_31
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_32
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_33
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_34
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_35
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_36
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_37
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_38
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_39
  · exact degreeEleven_normalTwo_orbitPairUpperCell_2_40

end

end Submission.Section7LowIndexSearch
