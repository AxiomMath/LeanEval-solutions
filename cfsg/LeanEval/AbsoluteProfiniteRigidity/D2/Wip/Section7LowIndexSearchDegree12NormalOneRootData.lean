module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexDegree12SwapSymmetry

@[expose] public section

/-! A one-step frontier for the first degree-twelve normal form. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

def degreeTwelveNormalOneRootBlock (i : Fin 12) :
    List (InvolutionFrontierState 12) :=
  involutionFrontierStateBlock 1 1 i normalTwelveOne

def degreeTwelveNormalOneRootTail : List (InvolutionFrontierState 12) :=
  involutionFrontierStateTail 1 1 12 normalTwelveOne

def degreeTwelveNormalOneRootBlocks :
    Fin 13 → List (InvolutionFrontierState 12) :=
  ![
    degreeTwelveNormalOneRootBlock 0,
    degreeTwelveNormalOneRootBlock 1,
    degreeTwelveNormalOneRootBlock 2,
    degreeTwelveNormalOneRootBlock 3,
    degreeTwelveNormalOneRootBlock 4,
    degreeTwelveNormalOneRootBlock 5,
    degreeTwelveNormalOneRootBlock 6,
    degreeTwelveNormalOneRootBlock 7,
    degreeTwelveNormalOneRootBlock 8,
    degreeTwelveNormalOneRootBlock 9,
    degreeTwelveNormalOneRootBlock 10,
    degreeTwelveNormalOneRootBlock 11,
    degreeTwelveNormalOneRootTail
  ]

theorem degreeTwelve_normalOne_rootBlocks_cover :
    (List.ofFn degreeTwelveNormalOneRootBlocks).flatten =
      compatibleInvolutionFrontierStates 1 normalTwelveOne := by
  change (List.ofFn (fun i : Fin 12 ↦
      involutionFrontierStateBlock 1 1 i normalTwelveOne)).flatten ++
        involutionFrontierStateTail 1 1 12 normalTwelveOne = _
  exact involutionFrontierStateBlocks_append_tail 1 1 12 normalTwelveOne

def degreeTwelveNormalOneRootCandidateBlocks :
    Fin 13 → List (Equiv.Perm (Fin 12)) := fun i ↦
  (degreeTwelveNormalOneRootBlocks i).flatMap
    (InvolutionFrontierState.candidates normalTwelveOne)

private theorem flatten_map_flatMap {α β : Type*}
    (blocks : List (List α)) (f : α → List β) :
    (blocks.map fun block ↦ block.flatMap f).flatten =
      blocks.flatten.flatMap f := by
  induction blocks with
  | nil => rfl
  | cons block blocks ih =>
      simp only [List.map_cons, List.flatten_cons, List.flatMap_append, ih]

theorem degreeTwelve_normalOne_rootCandidateBlocks_cover :
    (List.ofFn degreeTwelveNormalOneRootCandidateBlocks).flatten =
      compatibleInvolutions normalTwelveOne := by
  change (List.ofFn (fun i : Fin 13 ↦
    (degreeTwelveNormalOneRootBlocks i).flatMap
      (InvolutionFrontierState.candidates normalTwelveOne))).flatten = _
  rw [List.ofFn_comp' degreeTwelveNormalOneRootBlocks
    (fun block ↦ block.flatMap
      (InvolutionFrontierState.candidates normalTwelveOne))]
  rw [flatten_map_flatMap, degreeTwelve_normalOne_rootBlocks_cover]
  exact compatibleInvolutionFrontierStates_flatMap 1 normalTwelveOne

end

end Submission.Section7LowIndexSearch
