module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree11NormalTwoShallowData
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexOrbitPairNormalForm

@[expose] public section

namespace Submission.Section7LowIndexSearch

open Submission.Section7LowIndexModels

noncomputable section

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_4 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_5 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_6 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_7 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_8 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_9 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_10 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_11 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_12 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_13 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_14 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_15 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_16 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_17 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_18 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_19 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_20 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_21 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_22 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_23 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_24 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_25 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_26 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_27 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_28 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_29 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_30 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_31 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_32 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_33 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_34 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_35 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_36 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_37 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_38 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_39 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperCell_4_40 :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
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

theorem degreeEleven_normalTwo_orbitPairUpperRow_4
    (j : Fin 41) (h : 4 ≤ j.val) :
    checkNormalFormRowsOrbitPair 0 normalElevenTwo
      (degreeElevenNormalTwoShallowBlocks ⟨4, by omega⟩)
      (degreeElevenNormalTwoShallowBlocks j) degreeElevenModels = true := by
  fin_cases j
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_4
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_5
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_6
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_7
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_8
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_9
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_10
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_11
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_12
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_13
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_14
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_15
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_16
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_17
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_18
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_19
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_20
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_21
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_22
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_23
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_24
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_25
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_26
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_27
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_28
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_29
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_30
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_31
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_32
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_33
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_34
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_35
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_36
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_37
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_38
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_39
  · exact degreeEleven_normalTwo_orbitPairUpperCell_4_40

end

end Submission.Section7LowIndexSearch
