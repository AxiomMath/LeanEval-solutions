module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12NormalOneRootData
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexOrbitPairNormalForm

@[expose] public section

namespace Submission.Section7LowIndexSearch

open Submission.Section7LowIndexModels

noncomputable section

theorem degreeTwelve_normalOne_rootUpperCell_1_1 :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks ⟨1, by omega⟩)
      (degreeTwelveNormalOneRootCandidateBlocks ⟨1, by omega⟩)
      degreeTwelveModels = true := by
  rfl

theorem degreeTwelve_normalOne_rootUpperCell_1_2 :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks ⟨1, by omega⟩)
      (degreeTwelveNormalOneRootCandidateBlocks ⟨2, by omega⟩)
      degreeTwelveModels = true := by
  rfl

theorem degreeTwelve_normalOne_rootUpperCell_1_3 :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks ⟨1, by omega⟩)
      (degreeTwelveNormalOneRootCandidateBlocks ⟨3, by omega⟩)
      degreeTwelveModels = true := by
  rfl

theorem degreeTwelve_normalOne_rootUpperCell_1_4 :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks ⟨1, by omega⟩)
      (degreeTwelveNormalOneRootCandidateBlocks ⟨4, by omega⟩)
      degreeTwelveModels = true := by
  rfl

theorem degreeTwelve_normalOne_rootUpperCell_1_5 :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks ⟨1, by omega⟩)
      (degreeTwelveNormalOneRootCandidateBlocks ⟨5, by omega⟩)
      degreeTwelveModels = true := by
  rfl

theorem degreeTwelve_normalOne_rootUpperCell_1_6 :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks ⟨1, by omega⟩)
      (degreeTwelveNormalOneRootCandidateBlocks ⟨6, by omega⟩)
      degreeTwelveModels = true := by
  rfl

theorem degreeTwelve_normalOne_rootUpperCell_1_7 :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks ⟨1, by omega⟩)
      (degreeTwelveNormalOneRootCandidateBlocks ⟨7, by omega⟩)
      degreeTwelveModels = true := by
  rfl

theorem degreeTwelve_normalOne_rootUpperCell_1_8 :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks ⟨1, by omega⟩)
      (degreeTwelveNormalOneRootCandidateBlocks ⟨8, by omega⟩)
      degreeTwelveModels = true := by
  rfl

theorem degreeTwelve_normalOne_rootUpperCell_1_9 :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks ⟨1, by omega⟩)
      (degreeTwelveNormalOneRootCandidateBlocks ⟨9, by omega⟩)
      degreeTwelveModels = true := by
  rfl

theorem degreeTwelve_normalOne_rootUpperCell_1_10 :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks ⟨1, by omega⟩)
      (degreeTwelveNormalOneRootCandidateBlocks ⟨10, by omega⟩)
      degreeTwelveModels = true := by
  rfl

theorem degreeTwelve_normalOne_rootUpperCell_1_11 :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks ⟨1, by omega⟩)
      (degreeTwelveNormalOneRootCandidateBlocks ⟨11, by omega⟩)
      degreeTwelveModels = true := by
  rfl

theorem degreeTwelve_normalOne_rootUpperCell_1_12 :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks ⟨1, by omega⟩)
      (degreeTwelveNormalOneRootCandidateBlocks ⟨12, by omega⟩)
      degreeTwelveModels = true := by
  rfl

theorem degreeTwelve_normalOne_rootUpperRow_1
    (j : Fin 13) (h : 1 ≤ j.val) :
    checkNormalFormRowsOrbitPair 0 normalTwelveOne
      (degreeTwelveNormalOneRootCandidateBlocks ⟨1, by omega⟩)
      (degreeTwelveNormalOneRootCandidateBlocks j)
      degreeTwelveModels = true := by
  fin_cases j
  · simp at h
  · exact degreeTwelve_normalOne_rootUpperCell_1_1
  · exact degreeTwelve_normalOne_rootUpperCell_1_2
  · exact degreeTwelve_normalOne_rootUpperCell_1_3
  · exact degreeTwelve_normalOne_rootUpperCell_1_4
  · exact degreeTwelve_normalOne_rootUpperCell_1_5
  · exact degreeTwelve_normalOne_rootUpperCell_1_6
  · exact degreeTwelve_normalOne_rootUpperCell_1_7
  · exact degreeTwelve_normalOne_rootUpperCell_1_8
  · exact degreeTwelve_normalOne_rootUpperCell_1_9
  · exact degreeTwelve_normalOne_rootUpperCell_1_10
  · exact degreeTwelve_normalOne_rootUpperCell_1_11
  · exact degreeTwelve_normalOne_rootUpperCell_1_12

end

end Submission.Section7LowIndexSearch

