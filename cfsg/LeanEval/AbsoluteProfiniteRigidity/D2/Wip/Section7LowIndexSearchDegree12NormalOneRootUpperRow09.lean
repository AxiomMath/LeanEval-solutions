module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12NormalOneRootData
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexOrbitPairNormalForm

@[expose] public section

namespace Submission.Section7LowIndexSearch

open Submission.Section7LowIndexModels

noncomputable section

theorem degreeTwelve_normalOne_rootUpperCell_9_9 :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks ⟨9, by omega⟩)
      (degreeTwelveNormalOneRootCandidateBlocks ⟨9, by omega⟩)
      degreeTwelveModels = true := by
  rfl

theorem degreeTwelve_normalOne_rootUpperCell_9_10 :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks ⟨9, by omega⟩)
      (degreeTwelveNormalOneRootCandidateBlocks ⟨10, by omega⟩)
      degreeTwelveModels = true := by
  rfl

theorem degreeTwelve_normalOne_rootUpperCell_9_11 :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks ⟨9, by omega⟩)
      (degreeTwelveNormalOneRootCandidateBlocks ⟨11, by omega⟩)
      degreeTwelveModels = true := by
  rfl

theorem degreeTwelve_normalOne_rootUpperCell_9_12 :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks ⟨9, by omega⟩)
      (degreeTwelveNormalOneRootCandidateBlocks ⟨12, by omega⟩)
      degreeTwelveModels = true := by
  rfl

theorem degreeTwelve_normalOne_rootUpperRow_9
    (j : Fin 13) (h : 9 ≤ j.val) :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks ⟨9, by omega⟩)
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
  · exact degreeTwelve_normalOne_rootUpperCell_9_9
  · exact degreeTwelve_normalOne_rootUpperCell_9_10
  · exact degreeTwelve_normalOne_rootUpperCell_9_11
  · exact degreeTwelve_normalOne_rootUpperCell_9_12

end

end Submission.Section7LowIndexSearch

