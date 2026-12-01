module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree11NormalThreeShallowData
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexOrbitPairNormalForm

@[expose] public section

namespace Submission.Section7LowIndexSearch

open Submission.Section7LowIndexModels

noncomputable section

theorem degreeEleven_normalThree_orbitPairUpperCell_3_3 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_3_4 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨4, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_3_5 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨5, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_3_6 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨6, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_3_7 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨7, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_3_8 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨8, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_3_9 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨9, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_3_10 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨10, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_3_11 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨11, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_3_12 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨12, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_3_13 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨13, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_3_14 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨14, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_3_15 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨15, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_3_16 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨16, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_3_17 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨17, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_3_18 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨18, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_3_19 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨19, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_3_20 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨20, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_3_21 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨21, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_3_22 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨22, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_3_23 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨23, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_3_24 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨24, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_3_25 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨25, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_3_26 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨26, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_3_27 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨27, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_3_28 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨28, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_3_29 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨29, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_3_30 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_3_31 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_3_32 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_3_33 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_3_34 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperRow_3
    (j : Fin 35) (h : 3 ≤ j.val) :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨3, by omega⟩)
      (degreeElevenThreeShallowBlocks j) degreeElevenModels = true := by
  fin_cases j
  · simp at h
  · simp at h
  · simp at h
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_3
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_4
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_5
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_6
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_7
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_8
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_9
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_10
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_11
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_12
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_13
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_14
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_15
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_16
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_17
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_18
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_19
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_20
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_21
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_22
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_23
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_24
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_25
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_26
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_27
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_28
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_29
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_30
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_31
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_32
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_33
  · exact degreeEleven_normalThree_orbitPairUpperCell_3_34

end

end Submission.Section7LowIndexSearch
