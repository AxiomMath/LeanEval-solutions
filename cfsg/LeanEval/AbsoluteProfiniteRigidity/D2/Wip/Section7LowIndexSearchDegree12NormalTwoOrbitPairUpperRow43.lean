module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12NormalTwoShallowData
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexOrbitPairNormalForm

@[expose] public section

namespace Submission.Section7LowIndexSearch

open Submission.Section7LowIndexModels

noncomputable section

theorem degreeTwelve_normalTwo_orbitPairUpperCell_43_43 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨43, by omega⟩)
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

theorem degreeTwelve_normalTwo_orbitPairUpperCell_43_44 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨43, by omega⟩)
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

theorem degreeTwelve_normalTwo_orbitPairUpperCell_43_45 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨43, by omega⟩)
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

theorem degreeTwelve_normalTwo_orbitPairUpperCell_43_46 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨43, by omega⟩)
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

theorem degreeTwelve_normalTwo_orbitPairUpperCell_43_47 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨43, by omega⟩)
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

theorem degreeTwelve_normalTwo_orbitPairUpperRow_43
    (j : Fin 48) (h : 43 ≤ j.val) :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨43, by omega⟩)
      (degreeTwelveTwoShallowBlocks j) degreeTwelveModels = true := by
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
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_43_43
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_43_44
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_43_45
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_43_46
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_43_47

end

end Submission.Section7LowIndexSearch
