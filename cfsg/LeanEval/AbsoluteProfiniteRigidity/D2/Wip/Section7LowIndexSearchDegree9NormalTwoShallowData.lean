module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexExplicitFrontier
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ExplicitData

@[expose] public section

/-! Shallow vector representatives for the degree-nine second normal form. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

def degreeNineNormalTwoShallowPerm
    (values : Fin 9 → Fin 9)
    (hinvolution : ∀ i, values (values i) = i) :
    Equiv.Perm (Fin 9) where
  toFun := values
  invFun := values
  left_inv := hinvolution
  right_inv := hinvolution

def degreeNineNormalTwoShallowBlock00 : List (Equiv.Perm (Fin 9)) :=
  [
    degreeNineNormalTwoShallowPerm ![0, 1, 2, 3, 4, 5, 6, 7, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![0, 1, 2, 4, 3, 6, 5, 7, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![0, 1, 2, 4, 3, 7, 6, 5, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![0, 1, 2, 4, 3, 8, 6, 7, 5] (by decide),
    degreeNineNormalTwoShallowPerm ![0, 1, 2, 5, 6, 3, 4, 7, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![0, 1, 2, 5, 7, 3, 6, 4, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![0, 1, 2, 5, 8, 3, 6, 7, 4] (by decide),
    degreeNineNormalTwoShallowPerm ![0, 1, 2, 6, 5, 4, 3, 7, 8] (by decide)
  ]

theorem degreeNine_normalTwo_shallowBlock_data_0 :
    degreeNineNormalTwoShallowBlock00 = degreeNineNormalTwoBlock00 := by
  apply permLists_eq_of_explicitSameB
  rfl

def degreeNineNormalTwoShallowBlock01 : List (Equiv.Perm (Fin 9)) :=
  [
    degreeNineNormalTwoShallowPerm ![0, 1, 2, 7, 5, 4, 6, 3, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![0, 1, 2, 8, 5, 4, 6, 7, 3] (by decide),
    degreeNineNormalTwoShallowPerm ![0, 3, 4, 1, 2, 5, 6, 7, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![0, 4, 5, 3, 1, 2, 6, 7, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![0, 5, 3, 2, 4, 1, 6, 7, 8] (by decide)
  ]

theorem degreeNine_normalTwo_shallowBlock_data_1 :
    degreeNineNormalTwoShallowBlock01 = degreeNineNormalTwoBlock01 := by
  apply permLists_eq_of_explicitSameB
  rfl

def degreeNineNormalTwoShallowBlock02 : List (Equiv.Perm (Fin 9)) :=
  [
    degreeNineNormalTwoShallowPerm ![1, 0, 6, 3, 4, 5, 2, 7, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![1, 0, 6, 4, 3, 7, 2, 5, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![1, 0, 6, 4, 3, 8, 2, 7, 5] (by decide),
    degreeNineNormalTwoShallowPerm ![1, 0, 6, 5, 7, 3, 2, 4, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![1, 0, 6, 5, 8, 3, 2, 7, 4] (by decide),
    degreeNineNormalTwoShallowPerm ![1, 0, 6, 7, 5, 4, 2, 3, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![1, 0, 6, 8, 5, 4, 2, 7, 3] (by decide),
    degreeNineNormalTwoShallowPerm ![1, 0, 7, 3, 4, 5, 6, 2, 8] (by decide)
  ]

theorem degreeNine_normalTwo_shallowBlock_data_2 :
    degreeNineNormalTwoShallowBlock02 = degreeNineNormalTwoBlock02 := by
  apply permLists_eq_of_explicitSameB
  rfl

def degreeNineNormalTwoShallowBlock03 : List (Equiv.Perm (Fin 9)) :=
  [
    degreeNineNormalTwoShallowPerm ![1, 0, 7, 4, 3, 6, 5, 2, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![1, 0, 7, 4, 3, 8, 6, 2, 5] (by decide),
    degreeNineNormalTwoShallowPerm ![1, 0, 7, 5, 6, 3, 4, 2, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![1, 0, 7, 5, 8, 3, 6, 2, 4] (by decide),
    degreeNineNormalTwoShallowPerm ![1, 0, 7, 6, 5, 4, 3, 2, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![1, 0, 7, 8, 5, 4, 6, 2, 3] (by decide),
    degreeNineNormalTwoShallowPerm ![1, 0, 8, 3, 4, 5, 6, 7, 2] (by decide),
    degreeNineNormalTwoShallowPerm ![1, 0, 8, 4, 3, 6, 5, 7, 2] (by decide)
  ]

theorem degreeNine_normalTwo_shallowBlock_data_3 :
    degreeNineNormalTwoShallowBlock03 = degreeNineNormalTwoBlock03 := by
  apply permLists_eq_of_explicitSameB
  rfl

def degreeNineNormalTwoShallowBlock04 : List (Equiv.Perm (Fin 9)) :=
  [
    degreeNineNormalTwoShallowPerm ![1, 0, 8, 4, 3, 7, 6, 5, 2] (by decide),
    degreeNineNormalTwoShallowPerm ![1, 0, 8, 5, 6, 3, 4, 7, 2] (by decide),
    degreeNineNormalTwoShallowPerm ![1, 0, 8, 5, 7, 3, 6, 4, 2] (by decide),
    degreeNineNormalTwoShallowPerm ![1, 0, 8, 6, 5, 4, 3, 7, 2] (by decide),
    degreeNineNormalTwoShallowPerm ![1, 0, 8, 7, 5, 4, 6, 3, 2] (by decide)
  ]

theorem degreeNine_normalTwo_shallowBlock_data_4 :
    degreeNineNormalTwoShallowBlock04 = degreeNineNormalTwoBlock04 := by
  apply permLists_eq_of_explicitSameB
  rfl

def degreeNineNormalTwoShallowBlock05 : List (Equiv.Perm (Fin 9)) :=
  [
    degreeNineNormalTwoShallowPerm ![2, 6, 0, 3, 4, 5, 1, 7, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![2, 6, 0, 4, 3, 7, 1, 5, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![2, 6, 0, 4, 3, 8, 1, 7, 5] (by decide),
    degreeNineNormalTwoShallowPerm ![2, 6, 0, 5, 7, 3, 1, 4, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![2, 6, 0, 5, 8, 3, 1, 7, 4] (by decide),
    degreeNineNormalTwoShallowPerm ![2, 6, 0, 7, 5, 4, 1, 3, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![2, 6, 0, 8, 5, 4, 1, 7, 3] (by decide),
    degreeNineNormalTwoShallowPerm ![2, 7, 0, 3, 4, 5, 6, 1, 8] (by decide)
  ]

theorem degreeNine_normalTwo_shallowBlock_data_5 :
    degreeNineNormalTwoShallowBlock05 = degreeNineNormalTwoBlock05 := by
  apply permLists_eq_of_explicitSameB
  rfl

def degreeNineNormalTwoShallowBlock06 : List (Equiv.Perm (Fin 9)) :=
  [
    degreeNineNormalTwoShallowPerm ![2, 7, 0, 4, 3, 6, 5, 1, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![2, 7, 0, 4, 3, 8, 6, 1, 5] (by decide),
    degreeNineNormalTwoShallowPerm ![2, 7, 0, 5, 6, 3, 4, 1, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![2, 7, 0, 5, 8, 3, 6, 1, 4] (by decide),
    degreeNineNormalTwoShallowPerm ![2, 7, 0, 6, 5, 4, 3, 1, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![2, 7, 0, 8, 5, 4, 6, 1, 3] (by decide),
    degreeNineNormalTwoShallowPerm ![2, 8, 0, 3, 4, 5, 6, 7, 1] (by decide),
    degreeNineNormalTwoShallowPerm ![2, 8, 0, 4, 3, 6, 5, 7, 1] (by decide)
  ]

theorem degreeNine_normalTwo_shallowBlock_data_6 :
    degreeNineNormalTwoShallowBlock06 = degreeNineNormalTwoBlock06 := by
  apply permLists_eq_of_explicitSameB
  rfl

def degreeNineNormalTwoShallowBlock07 : List (Equiv.Perm (Fin 9)) :=
  [
    degreeNineNormalTwoShallowPerm ![2, 8, 0, 4, 3, 7, 6, 5, 1] (by decide),
    degreeNineNormalTwoShallowPerm ![2, 8, 0, 5, 6, 3, 4, 7, 1] (by decide),
    degreeNineNormalTwoShallowPerm ![2, 8, 0, 5, 7, 3, 6, 4, 1] (by decide),
    degreeNineNormalTwoShallowPerm ![2, 8, 0, 6, 5, 4, 3, 7, 1] (by decide),
    degreeNineNormalTwoShallowPerm ![2, 8, 0, 7, 5, 4, 6, 3, 1] (by decide)
  ]

theorem degreeNine_normalTwo_shallowBlock_data_7 :
    degreeNineNormalTwoShallowBlock07 = degreeNineNormalTwoBlock07 := by
  apply permLists_eq_of_explicitSameB
  rfl

def degreeNineNormalTwoShallowBlock08 : List (Equiv.Perm (Fin 9)) :=
  [
    degreeNineNormalTwoShallowPerm ![3, 1, 5, 0, 4, 2, 6, 7, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![3, 4, 2, 0, 1, 5, 6, 7, 8] (by decide)
  ]

theorem degreeNine_normalTwo_shallowBlock_data_8 :
    degreeNineNormalTwoShallowBlock08 = degreeNineNormalTwoBlock08 := by
  apply permLists_eq_of_explicitSameB
  rfl

def degreeNineNormalTwoShallowBlock09 : List (Equiv.Perm (Fin 9)) :=
  [
    degreeNineNormalTwoShallowPerm ![4, 1, 3, 2, 0, 5, 6, 7, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![4, 5, 2, 3, 0, 1, 6, 7, 8] (by decide)
  ]

theorem degreeNine_normalTwo_shallowBlock_data_9 :
    degreeNineNormalTwoShallowBlock09 = degreeNineNormalTwoBlock09 := by
  apply permLists_eq_of_explicitSameB
  rfl

def degreeNineNormalTwoShallowBlock10 : List (Equiv.Perm (Fin 9)) :=
  [
    degreeNineNormalTwoShallowPerm ![5, 1, 4, 3, 2, 0, 6, 7, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![5, 3, 2, 1, 4, 0, 6, 7, 8] (by decide)
  ]

theorem degreeNine_normalTwo_shallowBlock_data_10 :
    degreeNineNormalTwoShallowBlock10 = degreeNineNormalTwoBlock10 := by
  apply permLists_eq_of_explicitSameB
  rfl

def degreeNineNormalTwoShallowBlock11 : List (Equiv.Perm (Fin 9)) :=
  [
    degreeNineNormalTwoShallowPerm ![6, 2, 1, 3, 4, 5, 0, 7, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![6, 2, 1, 4, 3, 7, 0, 5, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![6, 2, 1, 4, 3, 8, 0, 7, 5] (by decide),
    degreeNineNormalTwoShallowPerm ![6, 2, 1, 5, 7, 3, 0, 4, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![6, 2, 1, 5, 8, 3, 0, 7, 4] (by decide),
    degreeNineNormalTwoShallowPerm ![6, 2, 1, 7, 5, 4, 0, 3, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![6, 2, 1, 8, 5, 4, 0, 7, 3] (by decide)
  ]

theorem degreeNine_normalTwo_shallowBlock_data_11 :
    degreeNineNormalTwoShallowBlock11 = degreeNineNormalTwoBlock11 := by
  apply permLists_eq_of_explicitSameB
  rfl

def degreeNineNormalTwoShallowBlock12 : List (Equiv.Perm (Fin 9)) :=
  [
    degreeNineNormalTwoShallowPerm ![7, 2, 1, 3, 4, 5, 6, 0, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![7, 2, 1, 4, 3, 6, 5, 0, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![7, 2, 1, 4, 3, 8, 6, 0, 5] (by decide),
    degreeNineNormalTwoShallowPerm ![7, 2, 1, 5, 6, 3, 4, 0, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![7, 2, 1, 5, 8, 3, 6, 0, 4] (by decide),
    degreeNineNormalTwoShallowPerm ![7, 2, 1, 6, 5, 4, 3, 0, 8] (by decide),
    degreeNineNormalTwoShallowPerm ![7, 2, 1, 8, 5, 4, 6, 0, 3] (by decide)
  ]

theorem degreeNine_normalTwo_shallowBlock_data_12 :
    degreeNineNormalTwoShallowBlock12 = degreeNineNormalTwoBlock12 := by
  apply permLists_eq_of_explicitSameB
  rfl

def degreeNineNormalTwoShallowBlock13 : List (Equiv.Perm (Fin 9)) :=
  [
    degreeNineNormalTwoShallowPerm ![8, 2, 1, 3, 4, 5, 6, 7, 0] (by decide),
    degreeNineNormalTwoShallowPerm ![8, 2, 1, 4, 3, 6, 5, 7, 0] (by decide),
    degreeNineNormalTwoShallowPerm ![8, 2, 1, 4, 3, 7, 6, 5, 0] (by decide),
    degreeNineNormalTwoShallowPerm ![8, 2, 1, 5, 6, 3, 4, 7, 0] (by decide),
    degreeNineNormalTwoShallowPerm ![8, 2, 1, 5, 7, 3, 6, 4, 0] (by decide),
    degreeNineNormalTwoShallowPerm ![8, 2, 1, 6, 5, 4, 3, 7, 0] (by decide),
    degreeNineNormalTwoShallowPerm ![8, 2, 1, 7, 5, 4, 6, 3, 0] (by decide)
  ]

theorem degreeNine_normalTwo_shallowBlock_data_13 :
    degreeNineNormalTwoShallowBlock13 = degreeNineNormalTwoBlock13 := by
  apply permLists_eq_of_explicitSameB
  rfl

def degreeNineNormalTwoShallowBlocks : Fin 14 → List (Equiv.Perm (Fin 9)) :=
  ![
    degreeNineNormalTwoShallowBlock00,
    degreeNineNormalTwoShallowBlock01,
    degreeNineNormalTwoShallowBlock02,
    degreeNineNormalTwoShallowBlock03,
    degreeNineNormalTwoShallowBlock04,
    degreeNineNormalTwoShallowBlock05,
    degreeNineNormalTwoShallowBlock06,
    degreeNineNormalTwoShallowBlock07,
    degreeNineNormalTwoShallowBlock08,
    degreeNineNormalTwoShallowBlock09,
    degreeNineNormalTwoShallowBlock10,
    degreeNineNormalTwoShallowBlock11,
    degreeNineNormalTwoShallowBlock12,
    degreeNineNormalTwoShallowBlock13
  ]

theorem degreeNine_normalTwo_shallowBlocks_cover :
    (List.ofFn degreeNineNormalTwoShallowBlocks).flatten =
      compatibleInvolutions normalNineTwo := by
  change ([
    degreeNineNormalTwoShallowBlock00,
    degreeNineNormalTwoShallowBlock01,
    degreeNineNormalTwoShallowBlock02,
    degreeNineNormalTwoShallowBlock03,
    degreeNineNormalTwoShallowBlock04,
    degreeNineNormalTwoShallowBlock05,
    degreeNineNormalTwoShallowBlock06,
    degreeNineNormalTwoShallowBlock07,
    degreeNineNormalTwoShallowBlock08,
    degreeNineNormalTwoShallowBlock09,
    degreeNineNormalTwoShallowBlock10,
    degreeNineNormalTwoShallowBlock11,
    degreeNineNormalTwoShallowBlock12,
    degreeNineNormalTwoShallowBlock13
  ] : List (List (Equiv.Perm (Fin 9)))).flatten = _
  rw [degreeNine_normalTwo_shallowBlock_data_0,
    degreeNine_normalTwo_shallowBlock_data_1,
    degreeNine_normalTwo_shallowBlock_data_2,
    degreeNine_normalTwo_shallowBlock_data_3,
    degreeNine_normalTwo_shallowBlock_data_4,
    degreeNine_normalTwo_shallowBlock_data_5,
    degreeNine_normalTwo_shallowBlock_data_6,
    degreeNine_normalTwo_shallowBlock_data_7,
    degreeNine_normalTwo_shallowBlock_data_8,
    degreeNine_normalTwo_shallowBlock_data_9,
    degreeNine_normalTwo_shallowBlock_data_10,
    degreeNine_normalTwo_shallowBlock_data_11,
    degreeNine_normalTwo_shallowBlock_data_12,
    degreeNine_normalTwo_shallowBlock_data_13]
  exact degreeNine_normalTwo_blocks_cover

end

end Submission.Section7LowIndexSearch
