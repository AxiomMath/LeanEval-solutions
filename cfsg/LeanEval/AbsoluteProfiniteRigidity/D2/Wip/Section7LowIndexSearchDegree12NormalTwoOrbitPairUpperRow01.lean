module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12NormalTwoShallowData
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexOrbitPairNormalForm

@[expose] public section

namespace Submission.Section7LowIndexSearch

open Submission.Section7LowIndexModels

noncomputable section

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_1 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_2 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨2, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_3 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨3, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_4 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨4, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_5 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨5, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_6 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨6, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_7 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨7, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_8 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨8, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_9 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨9, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_10 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨10, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_11 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨11, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_12 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨12, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_13 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨13, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_14 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨14, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_15 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨15, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_16 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨16, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_17 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨17, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_18 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨18, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_19 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨19, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_20 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨20, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_21 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨21, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_22 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨22, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_23 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨23, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_24 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨24, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_25 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨25, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_26 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨26, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_27 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨27, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_28 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨28, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_29 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨29, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_30 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨30, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_31 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨31, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_32 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨32, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_33 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨33, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_34 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨34, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_35 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨35, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_36 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨36, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_37 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨37, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_38 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨38, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_39 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨39, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_40 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨40, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_41 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨41, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_42 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨42, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_43 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨43, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_44 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨44, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_45 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨45, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_46 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨46, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperCell_1_47 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks ⟨47, by omega⟩)
      degreeTwelveModels = true := by
  apply checkNormalFormRowsOrbitPair_eq_true_of_split
    0 normalTwelveTwo _ _ degreeTwelveModels 4 4
  all_goals
    apply checkNormalFormRowsOrbitPair_eq_true_of_split
      0 normalTwelveTwo _ _ degreeTwelveModels 2 2
    all_goals
      apply checkNormalFormRowsOrbitPair_eq_true_of_split
        0 normalTwelveTwo _ _ degreeTwelveModels 1 1 <;> decide +kernel

theorem degreeTwelve_normalTwo_orbitPairUpperRow_1
    (j : Fin 48) (h : 1 ≤ j.val) :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨1, by omega⟩)
      (degreeTwelveTwoShallowBlocks j) degreeTwelveModels = true := by
  fin_cases j
  · simp at h
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_1
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_2
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_3
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_4
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_5
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_6
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_7
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_8
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_9
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_10
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_11
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_12
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_13
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_14
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_15
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_16
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_17
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_18
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_19
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_20
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_21
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_22
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_23
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_24
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_25
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_26
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_27
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_28
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_29
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_30
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_31
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_32
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_33
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_34
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_35
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_36
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_37
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_38
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_39
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_40
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_41
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_42
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_43
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_44
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_45
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_46
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_1_47

end

end Submission.Section7LowIndexSearch
