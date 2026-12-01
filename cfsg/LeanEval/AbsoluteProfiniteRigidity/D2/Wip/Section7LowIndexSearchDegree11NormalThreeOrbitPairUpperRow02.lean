module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree11NormalThreeShallowData
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexOrbitPairNormalForm

@[expose] public section

namespace Submission.Section7LowIndexSearch

open Submission.Section7LowIndexModels

noncomputable section

theorem degreeEleven_normalThree_orbitPairUpperCell_2_2 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
      degreeElevenModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalElevenThree _ _ degreeElevenModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalElevenThree _ _ degreeElevenModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalElevenThree _ _ degreeElevenModels 1 1 <;> decide +kernel

theorem degreeEleven_normalThree_orbitPairUpperCell_2_3 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_4 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_5 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_6 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_7 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_8 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_9 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_10 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_11 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_12 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_13 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_14 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_15 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_16 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_17 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_18 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_19 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_20 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_21 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_22 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_23 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_24 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_25 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_26 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_27 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_28 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_29 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_30 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_31 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_32 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_33 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperCell_2_34 :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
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

theorem degreeEleven_normalThree_orbitPairUpperRow_2
    (j : Fin 35) (h : 2 ≤ j.val) :
    checkNormalFormRowsOrbitPair 0 normalElevenThree
      (degreeElevenThreeShallowBlocks ⟨2, by omega⟩)
      (degreeElevenThreeShallowBlocks j) degreeElevenModels = true := by
  fin_cases j
  · simp at h
  · simp at h
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_2
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_3
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_4
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_5
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_6
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_7
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_8
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_9
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_10
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_11
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_12
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_13
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_14
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_15
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_16
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_17
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_18
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_19
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_20
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_21
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_22
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_23
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_24
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_25
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_26
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_27
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_28
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_29
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_30
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_31
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_32
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_33
  · exact degreeEleven_normalThree_orbitPairUpperCell_2_34

end

end Submission.Section7LowIndexSearch
