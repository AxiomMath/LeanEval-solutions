module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12NormalTwoShallowData
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexOrbitPairNormalForm

@[expose] public section

namespace Submission.Section7LowIndexSearch

open Submission.Section7LowIndexModels

noncomputable section

theorem degreeTwelve_normalTwo_orbitPairUpperCell_45_45 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨45, by omega⟩)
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

theorem degreeTwelve_normalTwo_orbitPairUpperCell_45_46 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨45, by omega⟩)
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

theorem degreeTwelve_normalTwo_orbitPairUpperCell_45_47 :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨45, by omega⟩)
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

theorem degreeTwelve_normalTwo_orbitPairUpperRow_45
    (j : Fin 48) (h : 45 ≤ j.val) :
    checkNormalFormRowsOrbitPair 0 normalTwelveTwo
      (degreeTwelveTwoShallowBlocks ⟨45, by omega⟩)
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
  · simp at h
  · simp at h
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_45_45
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_45_46
  · exact degreeTwelve_normalTwo_orbitPairUpperCell_45_47

end

end Submission.Section7LowIndexSearch
