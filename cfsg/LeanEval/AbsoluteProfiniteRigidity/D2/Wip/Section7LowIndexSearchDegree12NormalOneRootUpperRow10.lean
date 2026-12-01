module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12NormalOneRootData
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexOrbitPairNormalForm

@[expose] public section

namespace Submission.Section7LowIndexSearch

open Submission.Section7LowIndexModels

noncomputable section

theorem degreeTwelve_normalOne_rootUpperCell_10_10 :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks ⟨10, by omega⟩)
      (degreeTwelveNormalOneRootCandidateBlocks ⟨10, by omega⟩)
      degreeTwelveModels = true := by
  rfl

theorem degreeTwelve_normalOne_rootUpperCell_10_11 :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks ⟨10, by omega⟩)
      (degreeTwelveNormalOneRootCandidateBlocks ⟨11, by omega⟩)
      degreeTwelveModels = true := by
  rfl

theorem degreeTwelve_normalOne_rootUpperCell_10_12 :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks ⟨10, by omega⟩)
      (degreeTwelveNormalOneRootCandidateBlocks ⟨12, by omega⟩)
      degreeTwelveModels = true := by
  rfl

theorem degreeTwelve_normalOne_rootUpperRow_10
    (j : Fin 13) (h : 10 ≤ j.val) :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks ⟨10, by omega⟩)
      (degreeTwelveNormalOneRootCandidateBlocks j)
      degreeTwelveModels = true := by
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
  · exact degreeTwelve_normalOne_rootUpperCell_10_10
  · exact degreeTwelve_normalOne_rootUpperCell_10_11
  · exact degreeTwelve_normalOne_rootUpperCell_10_12

end

end Submission.Section7LowIndexSearch

