module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12NormalOneRootData
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexOrbitPairNormalForm

@[expose] public section

namespace Submission.Section7LowIndexSearch

open Submission.Section7LowIndexModels

noncomputable section

theorem degreeTwelve_normalOne_rootUpperCell_7_7 :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks ⟨7, by omega⟩)
      (degreeTwelveNormalOneRootCandidateBlocks ⟨7, by omega⟩)
      degreeTwelveModels = true := by
  rfl

theorem degreeTwelve_normalOne_rootUpperCell_7_8 :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks ⟨7, by omega⟩)
      (degreeTwelveNormalOneRootCandidateBlocks ⟨8, by omega⟩)
      degreeTwelveModels = true := by
  rfl

theorem degreeTwelve_normalOne_rootUpperCell_7_9 :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks ⟨7, by omega⟩)
      (degreeTwelveNormalOneRootCandidateBlocks ⟨9, by omega⟩)
      degreeTwelveModels = true := by
  rfl

theorem degreeTwelve_normalOne_rootUpperCell_7_10 :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks ⟨7, by omega⟩)
      (degreeTwelveNormalOneRootCandidateBlocks ⟨10, by omega⟩)
      degreeTwelveModels = true := by
  rfl

theorem degreeTwelve_normalOne_rootUpperCell_7_11 :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks ⟨7, by omega⟩)
      (degreeTwelveNormalOneRootCandidateBlocks ⟨11, by omega⟩)
      degreeTwelveModels = true := by
  rfl

theorem degreeTwelve_normalOne_rootUpperCell_7_12 :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks ⟨7, by omega⟩)
      (degreeTwelveNormalOneRootCandidateBlocks ⟨12, by omega⟩)
      degreeTwelveModels = true := by
  rfl

theorem degreeTwelve_normalOne_rootUpperRow_7
    (j : Fin 13) (h : 7 ≤ j.val) :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks ⟨7, by omega⟩)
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
  · exact degreeTwelve_normalOne_rootUpperCell_7_7
  · exact degreeTwelve_normalOne_rootUpperCell_7_8
  · exact degreeTwelve_normalOne_rootUpperCell_7_9
  · exact degreeTwelve_normalOne_rootUpperCell_7_10
  · exact degreeTwelve_normalOne_rootUpperCell_7_11
  · exact degreeTwelve_normalOne_rootUpperCell_7_12

end

end Submission.Section7LowIndexSearch

