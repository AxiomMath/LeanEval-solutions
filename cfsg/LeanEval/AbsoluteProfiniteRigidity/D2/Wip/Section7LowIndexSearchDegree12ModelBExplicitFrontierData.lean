module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierStates00
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierStates01
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierStates02
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierStates03
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierStates04
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierStates05
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierStates06
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierStates07

@[expose] public section

/-! Explicit depth-12 frontier data for degree-12 model B. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

/-! A shallow root decomposition keeps late frontier blocks independent of
the already traversed prefix.  In model B the first two paired-root branches
are empty and the remaining nine branches have 38 retained states each. -/

def degreeTwelveModelBFrontierRootChoices : List (Fin 12) :=
  (List.finRange 12).tail

def degreeTwelveModelBFixedRootBranch :
    List (InvolutionFrontierState 12) :=
  compatibleInvolutionFrontierStatesAux model12B.x 11 12
    degreeTwelveModelBFrontierRootChoices 1

def degreeTwelveModelBPairedRootBranch (c : Fin 12) :
    List (InvolutionFrontierState 12) :=
  compatibleInvolutionFrontierStatesAux model12B.x 11 12
    (degreeTwelveModelBFrontierRootChoices.erase c)
    (Equiv.swap 0 c * 1)

def degreeTwelveModelBPairedRootSuffix (k : ℕ) :
    List (InvolutionFrontierState 12) :=
  (degreeTwelveModelBFrontierRootChoices.drop k).flatMap
    degreeTwelveModelBPairedRootBranch

theorem degreeTwelve_modelB_root_partial :
    partialCubeCompatibleB model12B.x 1 (List.finRange 12) = true := by
  rfl

theorem degreeTwelve_modelB_root_cover :
    compatibleInvolutionFrontierStates 12 model12B.x =
      degreeTwelveModelBFixedRootBranch ++
        degreeTwelveModelBPairedRootSuffix 0 := by
  change compatibleInvolutionFrontierStatesAux model12B.x 12 13
    (List.finRange 12) 1 = _
  rw [compatibleInvolutionFrontierStatesAux.eq_def]
  simp only
  rw [if_pos degreeTwelve_modelB_root_partial]
  rfl

def degreeTwelveModelBFixedSecondChoices : List (Fin 12) :=
  degreeTwelveModelBFrontierRootChoices.tail

def degreeTwelveModelBFixedSecondBranch :
    List (InvolutionFrontierState 12) :=
  compatibleInvolutionFrontierStatesAux model12B.x 10 11
    degreeTwelveModelBFixedSecondChoices 1

def degreeTwelveModelBFixedSecondPairedBranch (c : Fin 12) :
    List (InvolutionFrontierState 12) :=
  compatibleInvolutionFrontierStatesAux model12B.x 10 11
    (degreeTwelveModelBFixedSecondChoices.erase c)
    (Equiv.swap 1 c * 1)

def degreeTwelveModelBFixedSecondPairedSuffix (k : ℕ) :
    List (InvolutionFrontierState 12) :=
  (degreeTwelveModelBFixedSecondChoices.drop k).flatMap
    degreeTwelveModelBFixedSecondPairedBranch

theorem degreeTwelve_modelB_fixedRoot_partial :
    partialCubeCompatibleB model12B.x 1
      degreeTwelveModelBFrontierRootChoices = true := by
  rfl

theorem degreeTwelve_modelB_fixedRoot_cover :
    degreeTwelveModelBFixedRootBranch =
      degreeTwelveModelBFixedSecondBranch ++
        degreeTwelveModelBFixedSecondPairedSuffix 0 := by
  change compatibleInvolutionFrontierStatesAux model12B.x 11 12
    degreeTwelveModelBFrontierRootChoices 1 = _
  rw [compatibleInvolutionFrontierStatesAux.eq_def]
  simp only
  rw [if_pos degreeTwelve_modelB_fixedRoot_partial]
  rfl

theorem degreeTwelve_modelB_fixedSecondBranch_take_length :
    (degreeTwelveModelBFixedSecondBranch.take 14).length = 14 := by
  rfl

theorem degreeTwelve_modelB_fixedSecondBranch_drop_length :
    (degreeTwelveModelBFixedSecondBranch.drop 14).length = 14 := by
  rfl

theorem degreeTwelve_modelB_fixedSecondBranch_length :
    degreeTwelveModelBFixedSecondBranch.length = 28 := by
  rw [← List.take_append_drop 14 degreeTwelveModelBFixedSecondBranch,
    List.length_append, degreeTwelve_modelB_fixedSecondBranch_take_length,
    degreeTwelve_modelB_fixedSecondBranch_drop_length]

theorem degreeTwelve_modelB_fixedSecondPairedSuffix_cons_0 :
    degreeTwelveModelBFixedSecondPairedSuffix 0 =
      degreeTwelveModelBFixedSecondPairedBranch 2 ++
        degreeTwelveModelBFixedSecondPairedSuffix 1 := by rfl

theorem degreeTwelve_modelB_fixedSecondPairedSuffix_cons_1 :
    degreeTwelveModelBFixedSecondPairedSuffix 1 =
      degreeTwelveModelBFixedSecondPairedBranch 3 ++
        degreeTwelveModelBFixedSecondPairedSuffix 2 := by rfl

theorem degreeTwelve_modelB_fixedSecondPairedSuffix_cons_2 :
    degreeTwelveModelBFixedSecondPairedSuffix 2 =
      degreeTwelveModelBFixedSecondPairedBranch 4 ++
        degreeTwelveModelBFixedSecondPairedSuffix 3 := by rfl

theorem degreeTwelve_modelB_fixedSecondPairedSuffix_cons_3 :
    degreeTwelveModelBFixedSecondPairedSuffix 3 =
      degreeTwelveModelBFixedSecondPairedBranch 5 ++
        degreeTwelveModelBFixedSecondPairedSuffix 4 := by rfl

theorem degreeTwelve_modelB_fixedSecondPairedSuffix_cons_4 :
    degreeTwelveModelBFixedSecondPairedSuffix 4 =
      degreeTwelveModelBFixedSecondPairedBranch 6 ++
        degreeTwelveModelBFixedSecondPairedSuffix 5 := by rfl

theorem degreeTwelve_modelB_fixedSecondPairedSuffix_cons_5 :
    degreeTwelveModelBFixedSecondPairedSuffix 5 =
      degreeTwelveModelBFixedSecondPairedBranch 7 ++
        degreeTwelveModelBFixedSecondPairedSuffix 6 := by rfl

theorem degreeTwelve_modelB_fixedSecondPairedSuffix_cons_6 :
    degreeTwelveModelBFixedSecondPairedSuffix 6 =
      degreeTwelveModelBFixedSecondPairedBranch 8 ++
        degreeTwelveModelBFixedSecondPairedSuffix 7 := by rfl

theorem degreeTwelve_modelB_fixedSecondPairedSuffix_cons_7 :
    degreeTwelveModelBFixedSecondPairedSuffix 7 =
      degreeTwelveModelBFixedSecondPairedBranch 9 ++
        degreeTwelveModelBFixedSecondPairedSuffix 8 := by rfl

theorem degreeTwelve_modelB_fixedSecondPairedSuffix_cons_8 :
    degreeTwelveModelBFixedSecondPairedSuffix 8 =
      degreeTwelveModelBFixedSecondPairedBranch 10 ++
        degreeTwelveModelBFixedSecondPairedSuffix 9 := by rfl

theorem degreeTwelve_modelB_fixedSecondPairedSuffix_cons_9 :
    degreeTwelveModelBFixedSecondPairedSuffix 9 =
      degreeTwelveModelBFixedSecondPairedBranch 11 ++
        degreeTwelveModelBFixedSecondPairedSuffix 10 := by rfl

theorem degreeTwelve_modelB_fixedSecondPairedBranch_two_empty :
    degreeTwelveModelBFixedSecondPairedBranch 2 = [] := by rfl

theorem degreeTwelve_modelB_fixedSecondPairedBranch_length_3 :
    (degreeTwelveModelBFixedSecondPairedBranch 3).length = 10 := by rfl

theorem degreeTwelve_modelB_fixedSecondPairedBranch_length_4 :
    (degreeTwelveModelBFixedSecondPairedBranch 4).length = 10 := by rfl

theorem degreeTwelve_modelB_fixedSecondPairedBranch_length_5 :
    (degreeTwelveModelBFixedSecondPairedBranch 5).length = 10 := by rfl

theorem degreeTwelve_modelB_fixedSecondPairedBranch_length_6 :
    (degreeTwelveModelBFixedSecondPairedBranch 6).length = 10 := by rfl

theorem degreeTwelve_modelB_fixedSecondPairedBranch_length_7 :
    (degreeTwelveModelBFixedSecondPairedBranch 7).length = 10 := by rfl

theorem degreeTwelve_modelB_fixedSecondPairedBranch_length_8 :
    (degreeTwelveModelBFixedSecondPairedBranch 8).length = 10 := by rfl

theorem degreeTwelve_modelB_fixedSecondPairedBranch_length_9 :
    (degreeTwelveModelBFixedSecondPairedBranch 9).length = 10 := by rfl

theorem degreeTwelve_modelB_fixedSecondPairedBranch_length_10 :
    (degreeTwelveModelBFixedSecondPairedBranch 10).length = 10 := by rfl

theorem degreeTwelve_modelB_fixedSecondPairedBranch_length_11 :
    (degreeTwelveModelBFixedSecondPairedBranch 11).length = 10 := by rfl

theorem degreeTwelve_modelB_fixedSecondPairedSuffix_empty_prefix :
    degreeTwelveModelBFixedSecondPairedSuffix 0 =
      degreeTwelveModelBFixedSecondPairedSuffix 1 := by
  rw [degreeTwelve_modelB_fixedSecondPairedSuffix_cons_0,
    degreeTwelve_modelB_fixedSecondPairedBranch_two_empty,
    List.nil_append]

theorem degreeTwelve_modelB_fixedSecondPairedSuffix_ten_empty :
    degreeTwelveModelBFixedSecondPairedSuffix 10 = [] := by rfl

theorem degreeTwelve_modelB_fixedSecondPairedSuffix_one_length :
    (degreeTwelveModelBFixedSecondPairedSuffix 1).length = 90 := by
  rw [degreeTwelve_modelB_fixedSecondPairedSuffix_cons_1,
    List.length_append,
    degreeTwelve_modelB_fixedSecondPairedBranch_length_3,
    degreeTwelve_modelB_fixedSecondPairedSuffix_cons_2,
    List.length_append,
    degreeTwelve_modelB_fixedSecondPairedBranch_length_4,
    degreeTwelve_modelB_fixedSecondPairedSuffix_cons_3,
    List.length_append,
    degreeTwelve_modelB_fixedSecondPairedBranch_length_5,
    degreeTwelve_modelB_fixedSecondPairedSuffix_cons_4,
    List.length_append,
    degreeTwelve_modelB_fixedSecondPairedBranch_length_6,
    degreeTwelve_modelB_fixedSecondPairedSuffix_cons_5,
    List.length_append,
    degreeTwelve_modelB_fixedSecondPairedBranch_length_7,
    degreeTwelve_modelB_fixedSecondPairedSuffix_cons_6,
    List.length_append,
    degreeTwelve_modelB_fixedSecondPairedBranch_length_8,
    degreeTwelve_modelB_fixedSecondPairedSuffix_cons_7,
    List.length_append,
    degreeTwelve_modelB_fixedSecondPairedBranch_length_9,
    degreeTwelve_modelB_fixedSecondPairedSuffix_cons_8,
    List.length_append,
    degreeTwelve_modelB_fixedSecondPairedBranch_length_10,
    degreeTwelve_modelB_fixedSecondPairedSuffix_cons_9,
    List.length_append,
    degreeTwelve_modelB_fixedSecondPairedBranch_length_11,
    degreeTwelve_modelB_fixedSecondPairedSuffix_ten_empty]
  rfl

theorem degreeTwelve_modelB_fixedSecondPairedSuffix_zero_length :
    (degreeTwelveModelBFixedSecondPairedSuffix 0).length = 90 := by
  rw [degreeTwelve_modelB_fixedSecondPairedSuffix_empty_prefix,
    degreeTwelve_modelB_fixedSecondPairedSuffix_one_length]

theorem degreeTwelve_modelB_fixedRootBranch_length :
    degreeTwelveModelBFixedRootBranch.length = 118 := by
  rw [degreeTwelve_modelB_fixedRoot_cover, List.length_append,
    degreeTwelve_modelB_fixedSecondBranch_length,
    degreeTwelve_modelB_fixedSecondPairedSuffix_zero_length]

theorem degreeTwelve_modelB_pairedRootBranch_one_empty :
    degreeTwelveModelBPairedRootBranch 1 = [] := by rfl

theorem degreeTwelve_modelB_pairedRootBranch_two_empty :
    degreeTwelveModelBPairedRootBranch 2 = [] := by rfl

theorem degreeTwelve_modelB_pairedRootSuffix_cons_0 :
    degreeTwelveModelBPairedRootSuffix 0 =
      degreeTwelveModelBPairedRootBranch 1 ++
        degreeTwelveModelBPairedRootSuffix 1 := by rfl

theorem degreeTwelve_modelB_pairedRootSuffix_cons_1 :
    degreeTwelveModelBPairedRootSuffix 1 =
      degreeTwelveModelBPairedRootBranch 2 ++
        degreeTwelveModelBPairedRootSuffix 2 := by rfl

theorem degreeTwelve_modelB_pairedRootSuffix_empty_prefix :
    degreeTwelveModelBPairedRootSuffix 0 =
      degreeTwelveModelBPairedRootSuffix 2 := by
  rw [degreeTwelve_modelB_pairedRootSuffix_cons_0,
    degreeTwelve_modelB_pairedRootBranch_one_empty,
    List.nil_append, degreeTwelve_modelB_pairedRootSuffix_cons_1,
    degreeTwelve_modelB_pairedRootBranch_two_empty, List.nil_append]

def degreeTwelveModelBFixedRootCheckpoint (k : ℕ) :
    List (InvolutionFrontierState 12) :=
  degreeTwelveModelBFixedSecondPairedSuffix k ++
    degreeTwelveModelBPairedRootSuffix 0

theorem degreeTwelve_modelB_frontier_drop_28_checkpoint :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 28 =
      degreeTwelveModelBFixedRootCheckpoint 1 := by
  rw [degreeTwelve_modelB_root_cover, degreeTwelve_modelB_fixedRoot_cover,
    List.append_assoc,
    ← degreeTwelve_modelB_fixedSecondBranch_length,
    List.drop_append_length,
    degreeTwelve_modelB_fixedSecondPairedSuffix_empty_prefix]
  rfl

theorem degreeTwelve_modelB_fixedRootCheckpoint_drop_1 :
    (degreeTwelveModelBFixedRootCheckpoint 1).drop 10 =
      degreeTwelveModelBFixedRootCheckpoint 2 := by
  unfold degreeTwelveModelBFixedRootCheckpoint
  rw [degreeTwelve_modelB_fixedSecondPairedSuffix_cons_1,
    List.append_assoc,
    ← degreeTwelve_modelB_fixedSecondPairedBranch_length_3,
    List.drop_append_length]

theorem degreeTwelve_modelB_fixedRootCheckpoint_drop_2 :
    (degreeTwelveModelBFixedRootCheckpoint 2).drop 10 =
      degreeTwelveModelBFixedRootCheckpoint 3 := by
  unfold degreeTwelveModelBFixedRootCheckpoint
  rw [degreeTwelve_modelB_fixedSecondPairedSuffix_cons_2,
    List.append_assoc,
    ← degreeTwelve_modelB_fixedSecondPairedBranch_length_4,
    List.drop_append_length]

theorem degreeTwelve_modelB_fixedRootCheckpoint_drop_3 :
    (degreeTwelveModelBFixedRootCheckpoint 3).drop 10 =
      degreeTwelveModelBFixedRootCheckpoint 4 := by
  unfold degreeTwelveModelBFixedRootCheckpoint
  rw [degreeTwelve_modelB_fixedSecondPairedSuffix_cons_3,
    List.append_assoc,
    ← degreeTwelve_modelB_fixedSecondPairedBranch_length_5,
    List.drop_append_length]

theorem degreeTwelve_modelB_fixedRootCheckpoint_drop_4 :
    (degreeTwelveModelBFixedRootCheckpoint 4).drop 10 =
      degreeTwelveModelBFixedRootCheckpoint 5 := by
  unfold degreeTwelveModelBFixedRootCheckpoint
  rw [degreeTwelve_modelB_fixedSecondPairedSuffix_cons_4,
    List.append_assoc,
    ← degreeTwelve_modelB_fixedSecondPairedBranch_length_6,
    List.drop_append_length]

theorem degreeTwelve_modelB_fixedRootCheckpoint_drop_5 :
    (degreeTwelveModelBFixedRootCheckpoint 5).drop 10 =
      degreeTwelveModelBFixedRootCheckpoint 6 := by
  unfold degreeTwelveModelBFixedRootCheckpoint
  rw [degreeTwelve_modelB_fixedSecondPairedSuffix_cons_5,
    List.append_assoc,
    ← degreeTwelve_modelB_fixedSecondPairedBranch_length_7,
    List.drop_append_length]

theorem degreeTwelve_modelB_fixedRootCheckpoint_drop_6 :
    (degreeTwelveModelBFixedRootCheckpoint 6).drop 10 =
      degreeTwelveModelBFixedRootCheckpoint 7 := by
  unfold degreeTwelveModelBFixedRootCheckpoint
  rw [degreeTwelve_modelB_fixedSecondPairedSuffix_cons_6,
    List.append_assoc,
    ← degreeTwelve_modelB_fixedSecondPairedBranch_length_8,
    List.drop_append_length]

theorem degreeTwelve_modelB_fixedRootCheckpoint_drop_7 :
    (degreeTwelveModelBFixedRootCheckpoint 7).drop 10 =
      degreeTwelveModelBFixedRootCheckpoint 8 := by
  unfold degreeTwelveModelBFixedRootCheckpoint
  rw [degreeTwelve_modelB_fixedSecondPairedSuffix_cons_7,
    List.append_assoc,
    ← degreeTwelve_modelB_fixedSecondPairedBranch_length_9,
    List.drop_append_length]

theorem degreeTwelve_modelB_fixedRootCheckpoint_drop_8 :
    (degreeTwelveModelBFixedRootCheckpoint 8).drop 10 =
      degreeTwelveModelBFixedRootCheckpoint 9 := by
  unfold degreeTwelveModelBFixedRootCheckpoint
  rw [degreeTwelve_modelB_fixedSecondPairedSuffix_cons_8,
    List.append_assoc,
    ← degreeTwelve_modelB_fixedSecondPairedBranch_length_10,
    List.drop_append_length]

theorem degreeTwelve_modelB_fixedRootCheckpoint_drop_9 :
    (degreeTwelveModelBFixedRootCheckpoint 9).drop 10 =
      degreeTwelveModelBFixedRootCheckpoint 10 := by
  unfold degreeTwelveModelBFixedRootCheckpoint
  rw [degreeTwelve_modelB_fixedSecondPairedSuffix_cons_9,
    List.append_assoc,
    ← degreeTwelve_modelB_fixedSecondPairedBranch_length_11,
    List.drop_append_length]

theorem degreeTwelve_modelB_frontier_drop_38_checkpoint :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 38 =
      degreeTwelveModelBFixedRootCheckpoint 2 := by
  rw [show 38 = 28 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_drop_28_checkpoint,
    degreeTwelve_modelB_fixedRootCheckpoint_drop_1]

theorem degreeTwelve_modelB_frontier_drop_48_checkpoint :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 48 =
      degreeTwelveModelBFixedRootCheckpoint 3 := by
  rw [show 48 = 38 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_drop_38_checkpoint,
    degreeTwelve_modelB_fixedRootCheckpoint_drop_2]

theorem degreeTwelve_modelB_frontier_drop_58_checkpoint :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 58 =
      degreeTwelveModelBFixedRootCheckpoint 4 := by
  rw [show 58 = 48 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_drop_48_checkpoint,
    degreeTwelve_modelB_fixedRootCheckpoint_drop_3]

theorem degreeTwelve_modelB_frontier_drop_68_checkpoint :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 68 =
      degreeTwelveModelBFixedRootCheckpoint 5 := by
  rw [show 68 = 58 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_drop_58_checkpoint,
    degreeTwelve_modelB_fixedRootCheckpoint_drop_4]

theorem degreeTwelve_modelB_frontier_drop_78_checkpoint :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 78 =
      degreeTwelveModelBFixedRootCheckpoint 6 := by
  rw [show 78 = 68 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_drop_68_checkpoint,
    degreeTwelve_modelB_fixedRootCheckpoint_drop_5]

theorem degreeTwelve_modelB_frontier_drop_88_checkpoint :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 88 =
      degreeTwelveModelBFixedRootCheckpoint 7 := by
  rw [show 88 = 78 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_drop_78_checkpoint,
    degreeTwelve_modelB_fixedRootCheckpoint_drop_6]

theorem degreeTwelve_modelB_frontier_drop_98_checkpoint :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 98 =
      degreeTwelveModelBFixedRootCheckpoint 8 := by
  rw [show 98 = 88 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_drop_88_checkpoint,
    degreeTwelve_modelB_fixedRootCheckpoint_drop_7]

theorem degreeTwelve_modelB_frontier_drop_108_checkpoint :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 108 =
      degreeTwelveModelBFixedRootCheckpoint 9 := by
  rw [show 108 = 98 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_drop_98_checkpoint,
    degreeTwelve_modelB_fixedRootCheckpoint_drop_8]

theorem degreeTwelve_modelB_frontier_drop_118_checkpoint :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 118 =
      degreeTwelveModelBFixedRootCheckpoint 10 := by
  rw [show 118 = 108 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_drop_108_checkpoint,
    degreeTwelve_modelB_fixedRootCheckpoint_drop_9]

theorem degreeTwelve_modelB_fixedRootCheckpoint_ten_eq :
    degreeTwelveModelBFixedRootCheckpoint 10 =
      degreeTwelveModelBPairedRootSuffix 0 := by
  unfold degreeTwelveModelBFixedRootCheckpoint
  rw [degreeTwelve_modelB_fixedSecondPairedSuffix_ten_empty,
    List.nil_append]

theorem degreeTwelve_modelB_frontier_drop_118_raw :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 118 =
      degreeTwelveModelBPairedRootSuffix 0 := by
  rw [degreeTwelve_modelB_frontier_drop_118_checkpoint,
    degreeTwelve_modelB_fixedRootCheckpoint_ten_eq]

theorem degreeTwelve_modelB_frontier_drop_118 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 118 =
      degreeTwelveModelBPairedRootSuffix 2 := by
  rw [degreeTwelve_modelB_frontier_drop_118_raw,
    degreeTwelve_modelB_pairedRootSuffix_empty_prefix]

theorem degreeTwelve_modelB_pairedRootSuffix_cons_2 :
    degreeTwelveModelBPairedRootSuffix 2 =
      degreeTwelveModelBPairedRootBranch 3 ++
        degreeTwelveModelBPairedRootSuffix 3 := by
  rfl

theorem degreeTwelve_modelB_pairedRootSuffix_cons_3 :
    degreeTwelveModelBPairedRootSuffix 3 =
      degreeTwelveModelBPairedRootBranch 4 ++
        degreeTwelveModelBPairedRootSuffix 4 := by
  rfl

theorem degreeTwelve_modelB_pairedRootSuffix_cons_4 :
    degreeTwelveModelBPairedRootSuffix 4 =
      degreeTwelveModelBPairedRootBranch 5 ++
        degreeTwelveModelBPairedRootSuffix 5 := by
  rfl

theorem degreeTwelve_modelB_pairedRootSuffix_cons_5 :
    degreeTwelveModelBPairedRootSuffix 5 =
      degreeTwelveModelBPairedRootBranch 6 ++
        degreeTwelveModelBPairedRootSuffix 6 := by
  rfl

theorem degreeTwelve_modelB_pairedRootSuffix_cons_6 :
    degreeTwelveModelBPairedRootSuffix 6 =
      degreeTwelveModelBPairedRootBranch 7 ++
        degreeTwelveModelBPairedRootSuffix 7 := by
  rfl

theorem degreeTwelve_modelB_pairedRootSuffix_cons_7 :
    degreeTwelveModelBPairedRootSuffix 7 =
      degreeTwelveModelBPairedRootBranch 8 ++
        degreeTwelveModelBPairedRootSuffix 8 := by
  rfl

theorem degreeTwelve_modelB_pairedRootSuffix_cons_8 :
    degreeTwelveModelBPairedRootSuffix 8 =
      degreeTwelveModelBPairedRootBranch 9 ++
        degreeTwelveModelBPairedRootSuffix 9 := by
  rfl

theorem degreeTwelve_modelB_pairedRootSuffix_cons_9 :
    degreeTwelveModelBPairedRootSuffix 9 =
      degreeTwelveModelBPairedRootBranch 10 ++
        degreeTwelveModelBPairedRootSuffix 10 := by
  rfl

/-! A second root layer bounds all top-level branch reductions. -/

def degreeTwelveModelBTopSecondChoices (c : Fin 12) : List (Fin 12) :=
  (degreeTwelveModelBFrontierRootChoices.erase c).tail

def degreeTwelveModelBTopSecondFixedBranch (c : Fin 12) :
    List (InvolutionFrontierState 12) :=
  compatibleInvolutionFrontierStatesAux model12B.x 10 11
    (degreeTwelveModelBTopSecondChoices c) (Equiv.swap 0 c * 1)

def degreeTwelveModelBTopSecondPairedBranch (c d : Fin 12) :
    List (InvolutionFrontierState 12) :=
  compatibleInvolutionFrontierStatesAux model12B.x 10 11
    ((degreeTwelveModelBTopSecondChoices c).erase d)
    (Equiv.swap 1 d * (Equiv.swap 0 c * 1))

def degreeTwelveModelBTopSecondPairedSuffix (c : Fin 12) (k : ℕ) :
    List (InvolutionFrontierState 12) :=
  ((degreeTwelveModelBTopSecondChoices c).drop k).flatMap
    (degreeTwelveModelBTopSecondPairedBranch c)

theorem degreeTwelve_modelB_topSecond_cover (c : Fin 12)
    (hremaining : degreeTwelveModelBFrontierRootChoices.erase c =
      1 :: degreeTwelveModelBTopSecondChoices c)
    (hpartial : partialCubeCompatibleB model12B.x
      (Equiv.swap 0 c * 1)
      (degreeTwelveModelBFrontierRootChoices.erase c) = true) :
    degreeTwelveModelBPairedRootBranch c =
      degreeTwelveModelBTopSecondFixedBranch c ++
        degreeTwelveModelBTopSecondPairedSuffix c 0 := by
  unfold degreeTwelveModelBPairedRootBranch
  rw [compatibleInvolutionFrontierStatesAux.eq_def]
  simp only
  rw [if_pos hpartial, hremaining]
  rfl

def degreeTwelveModelBTopThirdChoices (c d : Fin 12) :
    List (Fin 12) :=
  ((degreeTwelveModelBTopSecondChoices c).erase d).tail

def degreeTwelveModelBTopThirdFixedBranch (c d : Fin 12) :
    List (InvolutionFrontierState 12) :=
  compatibleInvolutionFrontierStatesAux model12B.x 9 10
    (degreeTwelveModelBTopThirdChoices c d)
    (Equiv.swap 1 d * (Equiv.swap 0 c * 1))

def degreeTwelveModelBTopThirdPairedBranch
    (c d e : Fin 12) : List (InvolutionFrontierState 12) :=
  compatibleInvolutionFrontierStatesAux model12B.x 9 10
    ((degreeTwelveModelBTopThirdChoices c d).erase e)
    (Equiv.swap 2 e *
      (Equiv.swap 1 d * (Equiv.swap 0 c * 1)))

def degreeTwelveModelBTopThirdPairedSuffix
    (c d : Fin 12) (k : ℕ) : List (InvolutionFrontierState 12) :=
  ((degreeTwelveModelBTopThirdChoices c d).drop k).flatMap
    (degreeTwelveModelBTopThirdPairedBranch c d)

theorem degreeTwelve_modelB_topThirdSuffix_cons
    (c d e : Fin 12) (k : ℕ)
    (h : (degreeTwelveModelBTopThirdChoices c d).drop k =
      e :: (degreeTwelveModelBTopThirdChoices c d).drop (k + 1)) :
    degreeTwelveModelBTopThirdPairedSuffix c d k =
      degreeTwelveModelBTopThirdPairedBranch c d e ++
        degreeTwelveModelBTopThirdPairedSuffix c d (k + 1) := by
  unfold degreeTwelveModelBTopThirdPairedSuffix
  rw [h]
  rfl

theorem degreeTwelve_modelB_topThirdSuffix_empty
    (c d : Fin 12) (k : ℕ)
    (h : (degreeTwelveModelBTopThirdChoices c d).drop k = []) :
    degreeTwelveModelBTopThirdPairedSuffix c d k = [] := by
  unfold degreeTwelveModelBTopThirdPairedSuffix
  rw [h]
  rfl

theorem degreeTwelve_modelB_topThird_cover (c d : Fin 12)
    (hremaining : (degreeTwelveModelBTopSecondChoices c).erase d =
      2 :: degreeTwelveModelBTopThirdChoices c d)
    (hpartial : partialCubeCompatibleB model12B.x
      (Equiv.swap 1 d * (Equiv.swap 0 c * 1))
      ((degreeTwelveModelBTopSecondChoices c).erase d) = true) :
    degreeTwelveModelBTopSecondPairedBranch c d =
      degreeTwelveModelBTopThirdFixedBranch c d ++
        degreeTwelveModelBTopThirdPairedSuffix c d 0 := by
  unfold degreeTwelveModelBTopSecondPairedBranch
  rw [compatibleInvolutionFrontierStatesAux.eq_def]
  simp only
  rw [if_pos hpartial, hremaining]
  rfl

theorem degreeTwelve_modelB_pairedRootSuffix_cons_10 :
    degreeTwelveModelBPairedRootSuffix 10 =
      degreeTwelveModelBPairedRootBranch 11 ++
        degreeTwelveModelBPairedRootSuffix 11 := by
  rfl

theorem degreeTwelve_modelB_pairedRootSuffix_eleven_empty :
    degreeTwelveModelBPairedRootSuffix 11 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdFixed_length_3_6 :
    (degreeTwelveModelBTopThirdFixedBranch 3 6).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_3_6 :
    degreeTwelveModelBTopThirdFixedBranch 3 6 = [] :=
  List.eq_nil_of_length_eq_zero
    degreeTwelve_modelB_topThirdFixed_length_3_6

theorem degreeTwelve_modelB_topThirdPaired_length_3_6_4 :
    (degreeTwelveModelBTopThirdPairedBranch 3 6 4).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_3_6_5 :
    (degreeTwelveModelBTopThirdPairedBranch 3 6 5).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_3_6_7 :
    (degreeTwelveModelBTopThirdPairedBranch 3 6 7).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_3_6_8 :
    (degreeTwelveModelBTopThirdPairedBranch 3 6 8).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_3_6_9 :
    (degreeTwelveModelBTopThirdPairedBranch 3 6 9).length = 1 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_3_6_10 :
    (degreeTwelveModelBTopThirdPairedBranch 3 6 10).length = 1 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_3_6_11 :
    (degreeTwelveModelBTopThirdPairedBranch 3 6 11).length = 1 := by rfl


theorem degreeTwelve_modelB_topThirdSuffix_cons_3_6_0 :
    degreeTwelveModelBTopThirdPairedSuffix 3 6 0 =
      degreeTwelveModelBTopThirdPairedBranch 3 6 4 ++
        degreeTwelveModelBTopThirdPairedSuffix 3 6 1 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_3_6_1 :
    degreeTwelveModelBTopThirdPairedSuffix 3 6 1 =
      degreeTwelveModelBTopThirdPairedBranch 3 6 5 ++
        degreeTwelveModelBTopThirdPairedSuffix 3 6 2 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_3_6_2 :
    degreeTwelveModelBTopThirdPairedSuffix 3 6 2 =
      degreeTwelveModelBTopThirdPairedBranch 3 6 7 ++
        degreeTwelveModelBTopThirdPairedSuffix 3 6 3 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_3_6_3 :
    degreeTwelveModelBTopThirdPairedSuffix 3 6 3 =
      degreeTwelveModelBTopThirdPairedBranch 3 6 8 ++
        degreeTwelveModelBTopThirdPairedSuffix 3 6 4 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_3_6_4 :
    degreeTwelveModelBTopThirdPairedSuffix 3 6 4 =
      degreeTwelveModelBTopThirdPairedBranch 3 6 9 ++
        degreeTwelveModelBTopThirdPairedSuffix 3 6 5 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_3_6_5 :
    degreeTwelveModelBTopThirdPairedSuffix 3 6 5 =
      degreeTwelveModelBTopThirdPairedBranch 3 6 10 ++
        degreeTwelveModelBTopThirdPairedSuffix 3 6 6 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_3_6_6 :
    degreeTwelveModelBTopThirdPairedSuffix 3 6 6 =
      degreeTwelveModelBTopThirdPairedBranch 3 6 11 ++
        degreeTwelveModelBTopThirdPairedSuffix 3 6 7 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_length_3_6_7 :
    (degreeTwelveModelBTopThirdPairedSuffix 3 6 7).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_length_3_6_6 :
    (degreeTwelveModelBTopThirdPairedSuffix 3 6 6).length = 1 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_3_6_6,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_3_6_11,
    degreeTwelve_modelB_topThirdSuffix_length_3_6_7]

theorem degreeTwelve_modelB_topThirdSuffix_length_3_6_5 :
    (degreeTwelveModelBTopThirdPairedSuffix 3 6 5).length = 2 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_3_6_5,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_3_6_10,
    degreeTwelve_modelB_topThirdSuffix_length_3_6_6]

theorem degreeTwelve_modelB_topThirdSuffix_length_3_6_4 :
    (degreeTwelveModelBTopThirdPairedSuffix 3 6 4).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_3_6_4,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_3_6_9,
    degreeTwelve_modelB_topThirdSuffix_length_3_6_5]

theorem degreeTwelve_modelB_topThirdSuffix_length_3_6_3 :
    (degreeTwelveModelBTopThirdPairedSuffix 3 6 3).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_3_6_3,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_3_6_8,
    degreeTwelve_modelB_topThirdSuffix_length_3_6_4]

theorem degreeTwelve_modelB_topThirdSuffix_length_3_6_2 :
    (degreeTwelveModelBTopThirdPairedSuffix 3 6 2).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_3_6_2,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_3_6_7,
    degreeTwelve_modelB_topThirdSuffix_length_3_6_3]

theorem degreeTwelve_modelB_topThirdSuffix_length_3_6_1 :
    (degreeTwelveModelBTopThirdPairedSuffix 3 6 1).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_3_6_1,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_3_6_5,
    degreeTwelve_modelB_topThirdSuffix_length_3_6_2]

theorem degreeTwelve_modelB_topThirdSuffix_length_3_6 :
    (degreeTwelveModelBTopThirdPairedSuffix 3 6 0).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_3_6_0,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_3_6_4,
    degreeTwelve_modelB_topThirdSuffix_length_3_6_1]

theorem degreeTwelve_modelB_topThirdFixed_length_3_7 :
    (degreeTwelveModelBTopThirdFixedBranch 3 7).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_3_7 :
    degreeTwelveModelBTopThirdFixedBranch 3 7 = [] :=
  List.eq_nil_of_length_eq_zero
    degreeTwelve_modelB_topThirdFixed_length_3_7

theorem degreeTwelve_modelB_topThirdPaired_length_3_7_4 :
    (degreeTwelveModelBTopThirdPairedBranch 3 7 4).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_3_7_5 :
    (degreeTwelveModelBTopThirdPairedBranch 3 7 5).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_3_7_6 :
    (degreeTwelveModelBTopThirdPairedBranch 3 7 6).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_3_7_8 :
    (degreeTwelveModelBTopThirdPairedBranch 3 7 8).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_3_7_9 :
    (degreeTwelveModelBTopThirdPairedBranch 3 7 9).length = 1 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_3_7_10 :
    (degreeTwelveModelBTopThirdPairedBranch 3 7 10).length = 1 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_3_7_11 :
    (degreeTwelveModelBTopThirdPairedBranch 3 7 11).length = 1 := by rfl


theorem degreeTwelve_modelB_topThirdSuffix_cons_3_7_0 :
    degreeTwelveModelBTopThirdPairedSuffix 3 7 0 =
      degreeTwelveModelBTopThirdPairedBranch 3 7 4 ++
        degreeTwelveModelBTopThirdPairedSuffix 3 7 1 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_3_7_1 :
    degreeTwelveModelBTopThirdPairedSuffix 3 7 1 =
      degreeTwelveModelBTopThirdPairedBranch 3 7 5 ++
        degreeTwelveModelBTopThirdPairedSuffix 3 7 2 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_3_7_2 :
    degreeTwelveModelBTopThirdPairedSuffix 3 7 2 =
      degreeTwelveModelBTopThirdPairedBranch 3 7 6 ++
        degreeTwelveModelBTopThirdPairedSuffix 3 7 3 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_3_7_3 :
    degreeTwelveModelBTopThirdPairedSuffix 3 7 3 =
      degreeTwelveModelBTopThirdPairedBranch 3 7 8 ++
        degreeTwelveModelBTopThirdPairedSuffix 3 7 4 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_3_7_4 :
    degreeTwelveModelBTopThirdPairedSuffix 3 7 4 =
      degreeTwelveModelBTopThirdPairedBranch 3 7 9 ++
        degreeTwelveModelBTopThirdPairedSuffix 3 7 5 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_3_7_5 :
    degreeTwelveModelBTopThirdPairedSuffix 3 7 5 =
      degreeTwelveModelBTopThirdPairedBranch 3 7 10 ++
        degreeTwelveModelBTopThirdPairedSuffix 3 7 6 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_3_7_6 :
    degreeTwelveModelBTopThirdPairedSuffix 3 7 6 =
      degreeTwelveModelBTopThirdPairedBranch 3 7 11 ++
        degreeTwelveModelBTopThirdPairedSuffix 3 7 7 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_length_3_7_7 :
    (degreeTwelveModelBTopThirdPairedSuffix 3 7 7).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_length_3_7_6 :
    (degreeTwelveModelBTopThirdPairedSuffix 3 7 6).length = 1 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_3_7_6,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_3_7_11,
    degreeTwelve_modelB_topThirdSuffix_length_3_7_7]

theorem degreeTwelve_modelB_topThirdSuffix_length_3_7_5 :
    (degreeTwelveModelBTopThirdPairedSuffix 3 7 5).length = 2 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_3_7_5,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_3_7_10,
    degreeTwelve_modelB_topThirdSuffix_length_3_7_6]

theorem degreeTwelve_modelB_topThirdSuffix_length_3_7_4 :
    (degreeTwelveModelBTopThirdPairedSuffix 3 7 4).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_3_7_4,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_3_7_9,
    degreeTwelve_modelB_topThirdSuffix_length_3_7_5]

theorem degreeTwelve_modelB_topThirdSuffix_length_3_7_3 :
    (degreeTwelveModelBTopThirdPairedSuffix 3 7 3).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_3_7_3,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_3_7_8,
    degreeTwelve_modelB_topThirdSuffix_length_3_7_4]

theorem degreeTwelve_modelB_topThirdSuffix_length_3_7_2 :
    (degreeTwelveModelBTopThirdPairedSuffix 3 7 2).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_3_7_2,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_3_7_6,
    degreeTwelve_modelB_topThirdSuffix_length_3_7_3]

theorem degreeTwelve_modelB_topThirdSuffix_length_3_7_1 :
    (degreeTwelveModelBTopThirdPairedSuffix 3 7 1).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_3_7_1,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_3_7_5,
    degreeTwelve_modelB_topThirdSuffix_length_3_7_2]

theorem degreeTwelve_modelB_topThirdSuffix_length_3_7 :
    (degreeTwelveModelBTopThirdPairedSuffix 3 7 0).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_3_7_0,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_3_7_4,
    degreeTwelve_modelB_topThirdSuffix_length_3_7_1]

theorem degreeTwelve_modelB_topThirdFixed_length_3_8 :
    (degreeTwelveModelBTopThirdFixedBranch 3 8).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_3_8 :
    degreeTwelveModelBTopThirdFixedBranch 3 8 = [] :=
  List.eq_nil_of_length_eq_zero
    degreeTwelve_modelB_topThirdFixed_length_3_8

theorem degreeTwelve_modelB_topThirdPaired_length_3_8_4 :
    (degreeTwelveModelBTopThirdPairedBranch 3 8 4).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_3_8_5 :
    (degreeTwelveModelBTopThirdPairedBranch 3 8 5).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_3_8_6 :
    (degreeTwelveModelBTopThirdPairedBranch 3 8 6).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_3_8_7 :
    (degreeTwelveModelBTopThirdPairedBranch 3 8 7).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_3_8_9 :
    (degreeTwelveModelBTopThirdPairedBranch 3 8 9).length = 1 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_3_8_10 :
    (degreeTwelveModelBTopThirdPairedBranch 3 8 10).length = 1 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_3_8_11 :
    (degreeTwelveModelBTopThirdPairedBranch 3 8 11).length = 1 := by rfl


theorem degreeTwelve_modelB_topThirdSuffix_cons_3_8_0 :
    degreeTwelveModelBTopThirdPairedSuffix 3 8 0 =
      degreeTwelveModelBTopThirdPairedBranch 3 8 4 ++
        degreeTwelveModelBTopThirdPairedSuffix 3 8 1 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_3_8_1 :
    degreeTwelveModelBTopThirdPairedSuffix 3 8 1 =
      degreeTwelveModelBTopThirdPairedBranch 3 8 5 ++
        degreeTwelveModelBTopThirdPairedSuffix 3 8 2 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_3_8_2 :
    degreeTwelveModelBTopThirdPairedSuffix 3 8 2 =
      degreeTwelveModelBTopThirdPairedBranch 3 8 6 ++
        degreeTwelveModelBTopThirdPairedSuffix 3 8 3 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_3_8_3 :
    degreeTwelveModelBTopThirdPairedSuffix 3 8 3 =
      degreeTwelveModelBTopThirdPairedBranch 3 8 7 ++
        degreeTwelveModelBTopThirdPairedSuffix 3 8 4 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_3_8_4 :
    degreeTwelveModelBTopThirdPairedSuffix 3 8 4 =
      degreeTwelveModelBTopThirdPairedBranch 3 8 9 ++
        degreeTwelveModelBTopThirdPairedSuffix 3 8 5 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_3_8_5 :
    degreeTwelveModelBTopThirdPairedSuffix 3 8 5 =
      degreeTwelveModelBTopThirdPairedBranch 3 8 10 ++
        degreeTwelveModelBTopThirdPairedSuffix 3 8 6 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_3_8_6 :
    degreeTwelveModelBTopThirdPairedSuffix 3 8 6 =
      degreeTwelveModelBTopThirdPairedBranch 3 8 11 ++
        degreeTwelveModelBTopThirdPairedSuffix 3 8 7 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_length_3_8_7 :
    (degreeTwelveModelBTopThirdPairedSuffix 3 8 7).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_length_3_8_6 :
    (degreeTwelveModelBTopThirdPairedSuffix 3 8 6).length = 1 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_3_8_6,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_3_8_11,
    degreeTwelve_modelB_topThirdSuffix_length_3_8_7]

theorem degreeTwelve_modelB_topThirdSuffix_length_3_8_5 :
    (degreeTwelveModelBTopThirdPairedSuffix 3 8 5).length = 2 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_3_8_5,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_3_8_10,
    degreeTwelve_modelB_topThirdSuffix_length_3_8_6]

theorem degreeTwelve_modelB_topThirdSuffix_length_3_8_4 :
    (degreeTwelveModelBTopThirdPairedSuffix 3 8 4).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_3_8_4,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_3_8_9,
    degreeTwelve_modelB_topThirdSuffix_length_3_8_5]

theorem degreeTwelve_modelB_topThirdSuffix_length_3_8_3 :
    (degreeTwelveModelBTopThirdPairedSuffix 3 8 3).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_3_8_3,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_3_8_7,
    degreeTwelve_modelB_topThirdSuffix_length_3_8_4]

theorem degreeTwelve_modelB_topThirdSuffix_length_3_8_2 :
    (degreeTwelveModelBTopThirdPairedSuffix 3 8 2).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_3_8_2,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_3_8_6,
    degreeTwelve_modelB_topThirdSuffix_length_3_8_3]

theorem degreeTwelve_modelB_topThirdSuffix_length_3_8_1 :
    (degreeTwelveModelBTopThirdPairedSuffix 3 8 1).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_3_8_1,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_3_8_5,
    degreeTwelve_modelB_topThirdSuffix_length_3_8_2]

theorem degreeTwelve_modelB_topThirdSuffix_length_3_8 :
    (degreeTwelveModelBTopThirdPairedSuffix 3 8 0).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_3_8_0,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_3_8_4,
    degreeTwelve_modelB_topThirdSuffix_length_3_8_1]

theorem degreeTwelve_modelB_topThirdFixed_length_3_10 :
    (degreeTwelveModelBTopThirdFixedBranch 3 10).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_3_10 :
    degreeTwelveModelBTopThirdFixedBranch 3 10 = [] :=
  List.eq_nil_of_length_eq_zero
    degreeTwelve_modelB_topThirdFixed_length_3_10


theorem degreeTwelve_modelB_topThirdSuffix_length_3_10 :
    (degreeTwelveModelBTopThirdPairedSuffix 3 10 0).length = 3 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_length_3_11 :
    (degreeTwelveModelBTopThirdFixedBranch 3 11).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_3_11 :
    degreeTwelveModelBTopThirdFixedBranch 3 11 = [] :=
  List.eq_nil_of_length_eq_zero
    degreeTwelve_modelB_topThirdFixed_length_3_11


theorem degreeTwelve_modelB_topThirdSuffix_length_3_11 :
    (degreeTwelveModelBTopThirdPairedSuffix 3 11 0).length = 3 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_length_4_6 :
    (degreeTwelveModelBTopThirdFixedBranch 4 6).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_4_6 :
    degreeTwelveModelBTopThirdFixedBranch 4 6 = [] :=
  List.eq_nil_of_length_eq_zero
    degreeTwelve_modelB_topThirdFixed_length_4_6

theorem degreeTwelve_modelB_topThirdPaired_length_4_6_3 :
    (degreeTwelveModelBTopThirdPairedBranch 4 6 3).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_4_6_5 :
    (degreeTwelveModelBTopThirdPairedBranch 4 6 5).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_4_6_7 :
    (degreeTwelveModelBTopThirdPairedBranch 4 6 7).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_4_6_8 :
    (degreeTwelveModelBTopThirdPairedBranch 4 6 8).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_4_6_9 :
    (degreeTwelveModelBTopThirdPairedBranch 4 6 9).length = 1 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_4_6_10 :
    (degreeTwelveModelBTopThirdPairedBranch 4 6 10).length = 1 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_4_6_11 :
    (degreeTwelveModelBTopThirdPairedBranch 4 6 11).length = 1 := by rfl


theorem degreeTwelve_modelB_topThirdSuffix_cons_4_6_0 :
    degreeTwelveModelBTopThirdPairedSuffix 4 6 0 =
      degreeTwelveModelBTopThirdPairedBranch 4 6 3 ++
        degreeTwelveModelBTopThirdPairedSuffix 4 6 1 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_4_6_1 :
    degreeTwelveModelBTopThirdPairedSuffix 4 6 1 =
      degreeTwelveModelBTopThirdPairedBranch 4 6 5 ++
        degreeTwelveModelBTopThirdPairedSuffix 4 6 2 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_4_6_2 :
    degreeTwelveModelBTopThirdPairedSuffix 4 6 2 =
      degreeTwelveModelBTopThirdPairedBranch 4 6 7 ++
        degreeTwelveModelBTopThirdPairedSuffix 4 6 3 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_4_6_3 :
    degreeTwelveModelBTopThirdPairedSuffix 4 6 3 =
      degreeTwelveModelBTopThirdPairedBranch 4 6 8 ++
        degreeTwelveModelBTopThirdPairedSuffix 4 6 4 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_4_6_4 :
    degreeTwelveModelBTopThirdPairedSuffix 4 6 4 =
      degreeTwelveModelBTopThirdPairedBranch 4 6 9 ++
        degreeTwelveModelBTopThirdPairedSuffix 4 6 5 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_4_6_5 :
    degreeTwelveModelBTopThirdPairedSuffix 4 6 5 =
      degreeTwelveModelBTopThirdPairedBranch 4 6 10 ++
        degreeTwelveModelBTopThirdPairedSuffix 4 6 6 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_4_6_6 :
    degreeTwelveModelBTopThirdPairedSuffix 4 6 6 =
      degreeTwelveModelBTopThirdPairedBranch 4 6 11 ++
        degreeTwelveModelBTopThirdPairedSuffix 4 6 7 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_length_4_6_7 :
    (degreeTwelveModelBTopThirdPairedSuffix 4 6 7).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_length_4_6_6 :
    (degreeTwelveModelBTopThirdPairedSuffix 4 6 6).length = 1 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_4_6_6,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_4_6_11,
    degreeTwelve_modelB_topThirdSuffix_length_4_6_7]

theorem degreeTwelve_modelB_topThirdSuffix_length_4_6_5 :
    (degreeTwelveModelBTopThirdPairedSuffix 4 6 5).length = 2 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_4_6_5,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_4_6_10,
    degreeTwelve_modelB_topThirdSuffix_length_4_6_6]

theorem degreeTwelve_modelB_topThirdSuffix_length_4_6_4 :
    (degreeTwelveModelBTopThirdPairedSuffix 4 6 4).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_4_6_4,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_4_6_9,
    degreeTwelve_modelB_topThirdSuffix_length_4_6_5]

theorem degreeTwelve_modelB_topThirdSuffix_length_4_6_3 :
    (degreeTwelveModelBTopThirdPairedSuffix 4 6 3).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_4_6_3,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_4_6_8,
    degreeTwelve_modelB_topThirdSuffix_length_4_6_4]

theorem degreeTwelve_modelB_topThirdSuffix_length_4_6_2 :
    (degreeTwelveModelBTopThirdPairedSuffix 4 6 2).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_4_6_2,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_4_6_7,
    degreeTwelve_modelB_topThirdSuffix_length_4_6_3]

theorem degreeTwelve_modelB_topThirdSuffix_length_4_6_1 :
    (degreeTwelveModelBTopThirdPairedSuffix 4 6 1).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_4_6_1,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_4_6_5,
    degreeTwelve_modelB_topThirdSuffix_length_4_6_2]

theorem degreeTwelve_modelB_topThirdSuffix_length_4_6 :
    (degreeTwelveModelBTopThirdPairedSuffix 4 6 0).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_4_6_0,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_4_6_3,
    degreeTwelve_modelB_topThirdSuffix_length_4_6_1]

theorem degreeTwelve_modelB_topThirdFixed_length_4_7 :
    (degreeTwelveModelBTopThirdFixedBranch 4 7).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_4_7 :
    degreeTwelveModelBTopThirdFixedBranch 4 7 = [] :=
  List.eq_nil_of_length_eq_zero
    degreeTwelve_modelB_topThirdFixed_length_4_7

theorem degreeTwelve_modelB_topThirdPaired_length_4_7_3 :
    (degreeTwelveModelBTopThirdPairedBranch 4 7 3).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_4_7_5 :
    (degreeTwelveModelBTopThirdPairedBranch 4 7 5).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_4_7_6 :
    (degreeTwelveModelBTopThirdPairedBranch 4 7 6).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_4_7_8 :
    (degreeTwelveModelBTopThirdPairedBranch 4 7 8).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_4_7_9 :
    (degreeTwelveModelBTopThirdPairedBranch 4 7 9).length = 1 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_4_7_10 :
    (degreeTwelveModelBTopThirdPairedBranch 4 7 10).length = 1 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_4_7_11 :
    (degreeTwelveModelBTopThirdPairedBranch 4 7 11).length = 1 := by rfl


theorem degreeTwelve_modelB_topThirdSuffix_cons_4_7_0 :
    degreeTwelveModelBTopThirdPairedSuffix 4 7 0 =
      degreeTwelveModelBTopThirdPairedBranch 4 7 3 ++
        degreeTwelveModelBTopThirdPairedSuffix 4 7 1 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_4_7_1 :
    degreeTwelveModelBTopThirdPairedSuffix 4 7 1 =
      degreeTwelveModelBTopThirdPairedBranch 4 7 5 ++
        degreeTwelveModelBTopThirdPairedSuffix 4 7 2 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_4_7_2 :
    degreeTwelveModelBTopThirdPairedSuffix 4 7 2 =
      degreeTwelveModelBTopThirdPairedBranch 4 7 6 ++
        degreeTwelveModelBTopThirdPairedSuffix 4 7 3 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_4_7_3 :
    degreeTwelveModelBTopThirdPairedSuffix 4 7 3 =
      degreeTwelveModelBTopThirdPairedBranch 4 7 8 ++
        degreeTwelveModelBTopThirdPairedSuffix 4 7 4 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_4_7_4 :
    degreeTwelveModelBTopThirdPairedSuffix 4 7 4 =
      degreeTwelveModelBTopThirdPairedBranch 4 7 9 ++
        degreeTwelveModelBTopThirdPairedSuffix 4 7 5 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_4_7_5 :
    degreeTwelveModelBTopThirdPairedSuffix 4 7 5 =
      degreeTwelveModelBTopThirdPairedBranch 4 7 10 ++
        degreeTwelveModelBTopThirdPairedSuffix 4 7 6 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_4_7_6 :
    degreeTwelveModelBTopThirdPairedSuffix 4 7 6 =
      degreeTwelveModelBTopThirdPairedBranch 4 7 11 ++
        degreeTwelveModelBTopThirdPairedSuffix 4 7 7 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_length_4_7_7 :
    (degreeTwelveModelBTopThirdPairedSuffix 4 7 7).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_length_4_7_6 :
    (degreeTwelveModelBTopThirdPairedSuffix 4 7 6).length = 1 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_4_7_6,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_4_7_11,
    degreeTwelve_modelB_topThirdSuffix_length_4_7_7]

theorem degreeTwelve_modelB_topThirdSuffix_length_4_7_5 :
    (degreeTwelveModelBTopThirdPairedSuffix 4 7 5).length = 2 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_4_7_5,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_4_7_10,
    degreeTwelve_modelB_topThirdSuffix_length_4_7_6]

theorem degreeTwelve_modelB_topThirdSuffix_length_4_7_4 :
    (degreeTwelveModelBTopThirdPairedSuffix 4 7 4).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_4_7_4,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_4_7_9,
    degreeTwelve_modelB_topThirdSuffix_length_4_7_5]

theorem degreeTwelve_modelB_topThirdSuffix_length_4_7_3 :
    (degreeTwelveModelBTopThirdPairedSuffix 4 7 3).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_4_7_3,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_4_7_8,
    degreeTwelve_modelB_topThirdSuffix_length_4_7_4]

theorem degreeTwelve_modelB_topThirdSuffix_length_4_7_2 :
    (degreeTwelveModelBTopThirdPairedSuffix 4 7 2).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_4_7_2,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_4_7_6,
    degreeTwelve_modelB_topThirdSuffix_length_4_7_3]

theorem degreeTwelve_modelB_topThirdSuffix_length_4_7_1 :
    (degreeTwelveModelBTopThirdPairedSuffix 4 7 1).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_4_7_1,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_4_7_5,
    degreeTwelve_modelB_topThirdSuffix_length_4_7_2]

theorem degreeTwelve_modelB_topThirdSuffix_length_4_7 :
    (degreeTwelveModelBTopThirdPairedSuffix 4 7 0).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_4_7_0,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_4_7_3,
    degreeTwelve_modelB_topThirdSuffix_length_4_7_1]

theorem degreeTwelve_modelB_topThirdFixed_length_4_8 :
    (degreeTwelveModelBTopThirdFixedBranch 4 8).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_4_8 :
    degreeTwelveModelBTopThirdFixedBranch 4 8 = [] :=
  List.eq_nil_of_length_eq_zero
    degreeTwelve_modelB_topThirdFixed_length_4_8

theorem degreeTwelve_modelB_topThirdPaired_length_4_8_3 :
    (degreeTwelveModelBTopThirdPairedBranch 4 8 3).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_4_8_5 :
    (degreeTwelveModelBTopThirdPairedBranch 4 8 5).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_4_8_6 :
    (degreeTwelveModelBTopThirdPairedBranch 4 8 6).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_4_8_7 :
    (degreeTwelveModelBTopThirdPairedBranch 4 8 7).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_4_8_9 :
    (degreeTwelveModelBTopThirdPairedBranch 4 8 9).length = 1 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_4_8_10 :
    (degreeTwelveModelBTopThirdPairedBranch 4 8 10).length = 1 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_4_8_11 :
    (degreeTwelveModelBTopThirdPairedBranch 4 8 11).length = 1 := by rfl


theorem degreeTwelve_modelB_topThirdSuffix_cons_4_8_0 :
    degreeTwelveModelBTopThirdPairedSuffix 4 8 0 =
      degreeTwelveModelBTopThirdPairedBranch 4 8 3 ++
        degreeTwelveModelBTopThirdPairedSuffix 4 8 1 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_4_8_1 :
    degreeTwelveModelBTopThirdPairedSuffix 4 8 1 =
      degreeTwelveModelBTopThirdPairedBranch 4 8 5 ++
        degreeTwelveModelBTopThirdPairedSuffix 4 8 2 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_4_8_2 :
    degreeTwelveModelBTopThirdPairedSuffix 4 8 2 =
      degreeTwelveModelBTopThirdPairedBranch 4 8 6 ++
        degreeTwelveModelBTopThirdPairedSuffix 4 8 3 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_4_8_3 :
    degreeTwelveModelBTopThirdPairedSuffix 4 8 3 =
      degreeTwelveModelBTopThirdPairedBranch 4 8 7 ++
        degreeTwelveModelBTopThirdPairedSuffix 4 8 4 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_4_8_4 :
    degreeTwelveModelBTopThirdPairedSuffix 4 8 4 =
      degreeTwelveModelBTopThirdPairedBranch 4 8 9 ++
        degreeTwelveModelBTopThirdPairedSuffix 4 8 5 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_4_8_5 :
    degreeTwelveModelBTopThirdPairedSuffix 4 8 5 =
      degreeTwelveModelBTopThirdPairedBranch 4 8 10 ++
        degreeTwelveModelBTopThirdPairedSuffix 4 8 6 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_4_8_6 :
    degreeTwelveModelBTopThirdPairedSuffix 4 8 6 =
      degreeTwelveModelBTopThirdPairedBranch 4 8 11 ++
        degreeTwelveModelBTopThirdPairedSuffix 4 8 7 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_length_4_8_7 :
    (degreeTwelveModelBTopThirdPairedSuffix 4 8 7).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_length_4_8_6 :
    (degreeTwelveModelBTopThirdPairedSuffix 4 8 6).length = 1 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_4_8_6,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_4_8_11,
    degreeTwelve_modelB_topThirdSuffix_length_4_8_7]

theorem degreeTwelve_modelB_topThirdSuffix_length_4_8_5 :
    (degreeTwelveModelBTopThirdPairedSuffix 4 8 5).length = 2 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_4_8_5,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_4_8_10,
    degreeTwelve_modelB_topThirdSuffix_length_4_8_6]

theorem degreeTwelve_modelB_topThirdSuffix_length_4_8_4 :
    (degreeTwelveModelBTopThirdPairedSuffix 4 8 4).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_4_8_4,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_4_8_9,
    degreeTwelve_modelB_topThirdSuffix_length_4_8_5]

theorem degreeTwelve_modelB_topThirdSuffix_length_4_8_3 :
    (degreeTwelveModelBTopThirdPairedSuffix 4 8 3).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_4_8_3,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_4_8_7,
    degreeTwelve_modelB_topThirdSuffix_length_4_8_4]

theorem degreeTwelve_modelB_topThirdSuffix_length_4_8_2 :
    (degreeTwelveModelBTopThirdPairedSuffix 4 8 2).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_4_8_2,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_4_8_6,
    degreeTwelve_modelB_topThirdSuffix_length_4_8_3]

theorem degreeTwelve_modelB_topThirdSuffix_length_4_8_1 :
    (degreeTwelveModelBTopThirdPairedSuffix 4 8 1).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_4_8_1,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_4_8_5,
    degreeTwelve_modelB_topThirdSuffix_length_4_8_2]

theorem degreeTwelve_modelB_topThirdSuffix_length_4_8 :
    (degreeTwelveModelBTopThirdPairedSuffix 4 8 0).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_4_8_0,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_4_8_3,
    degreeTwelve_modelB_topThirdSuffix_length_4_8_1]

theorem degreeTwelve_modelB_topThirdFixed_length_4_10 :
    (degreeTwelveModelBTopThirdFixedBranch 4 10).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_4_10 :
    degreeTwelveModelBTopThirdFixedBranch 4 10 = [] :=
  List.eq_nil_of_length_eq_zero
    degreeTwelve_modelB_topThirdFixed_length_4_10


theorem degreeTwelve_modelB_topThirdSuffix_length_4_10 :
    (degreeTwelveModelBTopThirdPairedSuffix 4 10 0).length = 3 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_length_4_11 :
    (degreeTwelveModelBTopThirdFixedBranch 4 11).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_4_11 :
    degreeTwelveModelBTopThirdFixedBranch 4 11 = [] :=
  List.eq_nil_of_length_eq_zero
    degreeTwelve_modelB_topThirdFixed_length_4_11


theorem degreeTwelve_modelB_topThirdSuffix_length_4_11 :
    (degreeTwelveModelBTopThirdPairedSuffix 4 11 0).length = 3 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_length_5_6 :
    (degreeTwelveModelBTopThirdFixedBranch 5 6).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_5_6 :
    degreeTwelveModelBTopThirdFixedBranch 5 6 = [] :=
  List.eq_nil_of_length_eq_zero
    degreeTwelve_modelB_topThirdFixed_length_5_6

theorem degreeTwelve_modelB_topThirdPaired_length_5_6_3 :
    (degreeTwelveModelBTopThirdPairedBranch 5 6 3).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_5_6_4 :
    (degreeTwelveModelBTopThirdPairedBranch 5 6 4).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_5_6_7 :
    (degreeTwelveModelBTopThirdPairedBranch 5 6 7).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_5_6_8 :
    (degreeTwelveModelBTopThirdPairedBranch 5 6 8).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_5_6_9 :
    (degreeTwelveModelBTopThirdPairedBranch 5 6 9).length = 1 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_5_6_10 :
    (degreeTwelveModelBTopThirdPairedBranch 5 6 10).length = 1 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_5_6_11 :
    (degreeTwelveModelBTopThirdPairedBranch 5 6 11).length = 1 := by rfl


theorem degreeTwelve_modelB_topThirdSuffix_cons_5_6_0 :
    degreeTwelveModelBTopThirdPairedSuffix 5 6 0 =
      degreeTwelveModelBTopThirdPairedBranch 5 6 3 ++
        degreeTwelveModelBTopThirdPairedSuffix 5 6 1 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_5_6_1 :
    degreeTwelveModelBTopThirdPairedSuffix 5 6 1 =
      degreeTwelveModelBTopThirdPairedBranch 5 6 4 ++
        degreeTwelveModelBTopThirdPairedSuffix 5 6 2 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_5_6_2 :
    degreeTwelveModelBTopThirdPairedSuffix 5 6 2 =
      degreeTwelveModelBTopThirdPairedBranch 5 6 7 ++
        degreeTwelveModelBTopThirdPairedSuffix 5 6 3 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_5_6_3 :
    degreeTwelveModelBTopThirdPairedSuffix 5 6 3 =
      degreeTwelveModelBTopThirdPairedBranch 5 6 8 ++
        degreeTwelveModelBTopThirdPairedSuffix 5 6 4 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_5_6_4 :
    degreeTwelveModelBTopThirdPairedSuffix 5 6 4 =
      degreeTwelveModelBTopThirdPairedBranch 5 6 9 ++
        degreeTwelveModelBTopThirdPairedSuffix 5 6 5 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_5_6_5 :
    degreeTwelveModelBTopThirdPairedSuffix 5 6 5 =
      degreeTwelveModelBTopThirdPairedBranch 5 6 10 ++
        degreeTwelveModelBTopThirdPairedSuffix 5 6 6 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_5_6_6 :
    degreeTwelveModelBTopThirdPairedSuffix 5 6 6 =
      degreeTwelveModelBTopThirdPairedBranch 5 6 11 ++
        degreeTwelveModelBTopThirdPairedSuffix 5 6 7 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_length_5_6_7 :
    (degreeTwelveModelBTopThirdPairedSuffix 5 6 7).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_length_5_6_6 :
    (degreeTwelveModelBTopThirdPairedSuffix 5 6 6).length = 1 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_5_6_6,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_5_6_11,
    degreeTwelve_modelB_topThirdSuffix_length_5_6_7]

theorem degreeTwelve_modelB_topThirdSuffix_length_5_6_5 :
    (degreeTwelveModelBTopThirdPairedSuffix 5 6 5).length = 2 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_5_6_5,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_5_6_10,
    degreeTwelve_modelB_topThirdSuffix_length_5_6_6]

theorem degreeTwelve_modelB_topThirdSuffix_length_5_6_4 :
    (degreeTwelveModelBTopThirdPairedSuffix 5 6 4).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_5_6_4,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_5_6_9,
    degreeTwelve_modelB_topThirdSuffix_length_5_6_5]

theorem degreeTwelve_modelB_topThirdSuffix_length_5_6_3 :
    (degreeTwelveModelBTopThirdPairedSuffix 5 6 3).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_5_6_3,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_5_6_8,
    degreeTwelve_modelB_topThirdSuffix_length_5_6_4]

theorem degreeTwelve_modelB_topThirdSuffix_length_5_6_2 :
    (degreeTwelveModelBTopThirdPairedSuffix 5 6 2).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_5_6_2,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_5_6_7,
    degreeTwelve_modelB_topThirdSuffix_length_5_6_3]

theorem degreeTwelve_modelB_topThirdSuffix_length_5_6_1 :
    (degreeTwelveModelBTopThirdPairedSuffix 5 6 1).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_5_6_1,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_5_6_4,
    degreeTwelve_modelB_topThirdSuffix_length_5_6_2]

theorem degreeTwelve_modelB_topThirdSuffix_length_5_6 :
    (degreeTwelveModelBTopThirdPairedSuffix 5 6 0).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_5_6_0,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_5_6_3,
    degreeTwelve_modelB_topThirdSuffix_length_5_6_1]

theorem degreeTwelve_modelB_topThirdFixed_length_5_7 :
    (degreeTwelveModelBTopThirdFixedBranch 5 7).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_5_7 :
    degreeTwelveModelBTopThirdFixedBranch 5 7 = [] :=
  List.eq_nil_of_length_eq_zero
    degreeTwelve_modelB_topThirdFixed_length_5_7

theorem degreeTwelve_modelB_topThirdPaired_length_5_7_3 :
    (degreeTwelveModelBTopThirdPairedBranch 5 7 3).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_5_7_4 :
    (degreeTwelveModelBTopThirdPairedBranch 5 7 4).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_5_7_6 :
    (degreeTwelveModelBTopThirdPairedBranch 5 7 6).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_5_7_8 :
    (degreeTwelveModelBTopThirdPairedBranch 5 7 8).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_5_7_9 :
    (degreeTwelveModelBTopThirdPairedBranch 5 7 9).length = 1 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_5_7_10 :
    (degreeTwelveModelBTopThirdPairedBranch 5 7 10).length = 1 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_5_7_11 :
    (degreeTwelveModelBTopThirdPairedBranch 5 7 11).length = 1 := by rfl


theorem degreeTwelve_modelB_topThirdSuffix_cons_5_7_0 :
    degreeTwelveModelBTopThirdPairedSuffix 5 7 0 =
      degreeTwelveModelBTopThirdPairedBranch 5 7 3 ++
        degreeTwelveModelBTopThirdPairedSuffix 5 7 1 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_5_7_1 :
    degreeTwelveModelBTopThirdPairedSuffix 5 7 1 =
      degreeTwelveModelBTopThirdPairedBranch 5 7 4 ++
        degreeTwelveModelBTopThirdPairedSuffix 5 7 2 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_5_7_2 :
    degreeTwelveModelBTopThirdPairedSuffix 5 7 2 =
      degreeTwelveModelBTopThirdPairedBranch 5 7 6 ++
        degreeTwelveModelBTopThirdPairedSuffix 5 7 3 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_5_7_3 :
    degreeTwelveModelBTopThirdPairedSuffix 5 7 3 =
      degreeTwelveModelBTopThirdPairedBranch 5 7 8 ++
        degreeTwelveModelBTopThirdPairedSuffix 5 7 4 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_5_7_4 :
    degreeTwelveModelBTopThirdPairedSuffix 5 7 4 =
      degreeTwelveModelBTopThirdPairedBranch 5 7 9 ++
        degreeTwelveModelBTopThirdPairedSuffix 5 7 5 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_5_7_5 :
    degreeTwelveModelBTopThirdPairedSuffix 5 7 5 =
      degreeTwelveModelBTopThirdPairedBranch 5 7 10 ++
        degreeTwelveModelBTopThirdPairedSuffix 5 7 6 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_5_7_6 :
    degreeTwelveModelBTopThirdPairedSuffix 5 7 6 =
      degreeTwelveModelBTopThirdPairedBranch 5 7 11 ++
        degreeTwelveModelBTopThirdPairedSuffix 5 7 7 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_length_5_7_7 :
    (degreeTwelveModelBTopThirdPairedSuffix 5 7 7).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_length_5_7_6 :
    (degreeTwelveModelBTopThirdPairedSuffix 5 7 6).length = 1 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_5_7_6,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_5_7_11,
    degreeTwelve_modelB_topThirdSuffix_length_5_7_7]

theorem degreeTwelve_modelB_topThirdSuffix_length_5_7_5 :
    (degreeTwelveModelBTopThirdPairedSuffix 5 7 5).length = 2 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_5_7_5,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_5_7_10,
    degreeTwelve_modelB_topThirdSuffix_length_5_7_6]

theorem degreeTwelve_modelB_topThirdSuffix_length_5_7_4 :
    (degreeTwelveModelBTopThirdPairedSuffix 5 7 4).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_5_7_4,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_5_7_9,
    degreeTwelve_modelB_topThirdSuffix_length_5_7_5]

theorem degreeTwelve_modelB_topThirdSuffix_length_5_7_3 :
    (degreeTwelveModelBTopThirdPairedSuffix 5 7 3).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_5_7_3,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_5_7_8,
    degreeTwelve_modelB_topThirdSuffix_length_5_7_4]

theorem degreeTwelve_modelB_topThirdSuffix_length_5_7_2 :
    (degreeTwelveModelBTopThirdPairedSuffix 5 7 2).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_5_7_2,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_5_7_6,
    degreeTwelve_modelB_topThirdSuffix_length_5_7_3]

theorem degreeTwelve_modelB_topThirdSuffix_length_5_7_1 :
    (degreeTwelveModelBTopThirdPairedSuffix 5 7 1).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_5_7_1,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_5_7_4,
    degreeTwelve_modelB_topThirdSuffix_length_5_7_2]

theorem degreeTwelve_modelB_topThirdSuffix_length_5_7 :
    (degreeTwelveModelBTopThirdPairedSuffix 5 7 0).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_5_7_0,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_5_7_3,
    degreeTwelve_modelB_topThirdSuffix_length_5_7_1]

theorem degreeTwelve_modelB_topThirdFixed_length_5_8 :
    (degreeTwelveModelBTopThirdFixedBranch 5 8).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_5_8 :
    degreeTwelveModelBTopThirdFixedBranch 5 8 = [] :=
  List.eq_nil_of_length_eq_zero
    degreeTwelve_modelB_topThirdFixed_length_5_8

theorem degreeTwelve_modelB_topThirdPaired_length_5_8_3 :
    (degreeTwelveModelBTopThirdPairedBranch 5 8 3).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_5_8_4 :
    (degreeTwelveModelBTopThirdPairedBranch 5 8 4).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_5_8_6 :
    (degreeTwelveModelBTopThirdPairedBranch 5 8 6).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_5_8_7 :
    (degreeTwelveModelBTopThirdPairedBranch 5 8 7).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_5_8_9 :
    (degreeTwelveModelBTopThirdPairedBranch 5 8 9).length = 1 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_5_8_10 :
    (degreeTwelveModelBTopThirdPairedBranch 5 8 10).length = 1 := by rfl

theorem degreeTwelve_modelB_topThirdPaired_length_5_8_11 :
    (degreeTwelveModelBTopThirdPairedBranch 5 8 11).length = 1 := by rfl


theorem degreeTwelve_modelB_topThirdSuffix_cons_5_8_0 :
    degreeTwelveModelBTopThirdPairedSuffix 5 8 0 =
      degreeTwelveModelBTopThirdPairedBranch 5 8 3 ++
        degreeTwelveModelBTopThirdPairedSuffix 5 8 1 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_5_8_1 :
    degreeTwelveModelBTopThirdPairedSuffix 5 8 1 =
      degreeTwelveModelBTopThirdPairedBranch 5 8 4 ++
        degreeTwelveModelBTopThirdPairedSuffix 5 8 2 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_5_8_2 :
    degreeTwelveModelBTopThirdPairedSuffix 5 8 2 =
      degreeTwelveModelBTopThirdPairedBranch 5 8 6 ++
        degreeTwelveModelBTopThirdPairedSuffix 5 8 3 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_5_8_3 :
    degreeTwelveModelBTopThirdPairedSuffix 5 8 3 =
      degreeTwelveModelBTopThirdPairedBranch 5 8 7 ++
        degreeTwelveModelBTopThirdPairedSuffix 5 8 4 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_5_8_4 :
    degreeTwelveModelBTopThirdPairedSuffix 5 8 4 =
      degreeTwelveModelBTopThirdPairedBranch 5 8 9 ++
        degreeTwelveModelBTopThirdPairedSuffix 5 8 5 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_5_8_5 :
    degreeTwelveModelBTopThirdPairedSuffix 5 8 5 =
      degreeTwelveModelBTopThirdPairedBranch 5 8 10 ++
        degreeTwelveModelBTopThirdPairedSuffix 5 8 6 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_cons_5_8_6 :
    degreeTwelveModelBTopThirdPairedSuffix 5 8 6 =
      degreeTwelveModelBTopThirdPairedBranch 5 8 11 ++
        degreeTwelveModelBTopThirdPairedSuffix 5 8 7 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_length_5_8_7 :
    (degreeTwelveModelBTopThirdPairedSuffix 5 8 7).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdSuffix_length_5_8_6 :
    (degreeTwelveModelBTopThirdPairedSuffix 5 8 6).length = 1 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_5_8_6,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_5_8_11,
    degreeTwelve_modelB_topThirdSuffix_length_5_8_7]

theorem degreeTwelve_modelB_topThirdSuffix_length_5_8_5 :
    (degreeTwelveModelBTopThirdPairedSuffix 5 8 5).length = 2 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_5_8_5,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_5_8_10,
    degreeTwelve_modelB_topThirdSuffix_length_5_8_6]

theorem degreeTwelve_modelB_topThirdSuffix_length_5_8_4 :
    (degreeTwelveModelBTopThirdPairedSuffix 5 8 4).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_5_8_4,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_5_8_9,
    degreeTwelve_modelB_topThirdSuffix_length_5_8_5]

theorem degreeTwelve_modelB_topThirdSuffix_length_5_8_3 :
    (degreeTwelveModelBTopThirdPairedSuffix 5 8 3).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_5_8_3,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_5_8_7,
    degreeTwelve_modelB_topThirdSuffix_length_5_8_4]

theorem degreeTwelve_modelB_topThirdSuffix_length_5_8_2 :
    (degreeTwelveModelBTopThirdPairedSuffix 5 8 2).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_5_8_2,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_5_8_6,
    degreeTwelve_modelB_topThirdSuffix_length_5_8_3]

theorem degreeTwelve_modelB_topThirdSuffix_length_5_8_1 :
    (degreeTwelveModelBTopThirdPairedSuffix 5 8 1).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_5_8_1,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_5_8_4,
    degreeTwelve_modelB_topThirdSuffix_length_5_8_2]

theorem degreeTwelve_modelB_topThirdSuffix_length_5_8 :
    (degreeTwelveModelBTopThirdPairedSuffix 5 8 0).length = 3 := by
  rw [degreeTwelve_modelB_topThirdSuffix_cons_5_8_0,
    List.length_append,
    degreeTwelve_modelB_topThirdPaired_length_5_8_3,
    degreeTwelve_modelB_topThirdSuffix_length_5_8_1]

theorem degreeTwelve_modelB_topThirdFixed_length_5_10 :
    (degreeTwelveModelBTopThirdFixedBranch 5 10).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_5_10 :
    degreeTwelveModelBTopThirdFixedBranch 5 10 = [] :=
  List.eq_nil_of_length_eq_zero
    degreeTwelve_modelB_topThirdFixed_length_5_10


theorem degreeTwelve_modelB_topThirdSuffix_length_5_10 :
    (degreeTwelveModelBTopThirdPairedSuffix 5 10 0).length = 3 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_length_5_11 :
    (degreeTwelveModelBTopThirdFixedBranch 5 11).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_5_11 :
    degreeTwelveModelBTopThirdFixedBranch 5 11 = [] :=
  List.eq_nil_of_length_eq_zero
    degreeTwelve_modelB_topThirdFixed_length_5_11


theorem degreeTwelve_modelB_topThirdSuffix_length_5_11 :
    (degreeTwelveModelBTopThirdPairedSuffix 5 11 0).length = 3 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_length_6_3 :
    (degreeTwelveModelBTopThirdFixedBranch 6 3).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_6_3 :
    degreeTwelveModelBTopThirdFixedBranch 6 3 = [] :=
  List.eq_nil_of_length_eq_zero
    degreeTwelve_modelB_topThirdFixed_length_6_3


theorem degreeTwelve_modelB_topThirdSuffix_length_6_3 :
    (degreeTwelveModelBTopThirdPairedSuffix 6 3 0).length = 3 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_length_6_4 :
    (degreeTwelveModelBTopThirdFixedBranch 6 4).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_6_4 :
    degreeTwelveModelBTopThirdFixedBranch 6 4 = [] :=
  List.eq_nil_of_length_eq_zero
    degreeTwelve_modelB_topThirdFixed_length_6_4


theorem degreeTwelve_modelB_topThirdSuffix_length_6_4 :
    (degreeTwelveModelBTopThirdPairedSuffix 6 4 0).length = 3 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_length_6_5 :
    (degreeTwelveModelBTopThirdFixedBranch 6 5).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_6_5 :
    degreeTwelveModelBTopThirdFixedBranch 6 5 = [] :=
  List.eq_nil_of_length_eq_zero
    degreeTwelve_modelB_topThirdFixed_length_6_5


theorem degreeTwelve_modelB_topThirdSuffix_length_6_5 :
    (degreeTwelveModelBTopThirdPairedSuffix 6 5 0).length = 3 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_length_7_4 :
    (degreeTwelveModelBTopThirdFixedBranch 7 4).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_7_4 :
    degreeTwelveModelBTopThirdFixedBranch 7 4 = [] :=
  List.eq_nil_of_length_eq_zero
    degreeTwelve_modelB_topThirdFixed_length_7_4


theorem degreeTwelve_modelB_topThirdSuffix_length_7_4 :
    (degreeTwelveModelBTopThirdPairedSuffix 7 4 0).length = 3 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_length_7_9 :
    (degreeTwelveModelBTopThirdFixedBranch 7 9).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_7_9 :
    degreeTwelveModelBTopThirdFixedBranch 7 9 = [] :=
  List.eq_nil_of_length_eq_zero
    degreeTwelve_modelB_topThirdFixed_length_7_9


theorem degreeTwelve_modelB_topThirdSuffix_length_7_9 :
    (degreeTwelveModelBTopThirdPairedSuffix 7 9 0).length = 3 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_length_8_3 :
    (degreeTwelveModelBTopThirdFixedBranch 8 3).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_8_3 :
    degreeTwelveModelBTopThirdFixedBranch 8 3 = [] :=
  List.eq_nil_of_length_eq_zero
    degreeTwelve_modelB_topThirdFixed_length_8_3


theorem degreeTwelve_modelB_topThirdSuffix_length_8_3 :
    (degreeTwelveModelBTopThirdPairedSuffix 8 3 0).length = 3 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_length_8_4 :
    (degreeTwelveModelBTopThirdFixedBranch 8 4).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_8_4 :
    degreeTwelveModelBTopThirdFixedBranch 8 4 = [] :=
  List.eq_nil_of_length_eq_zero
    degreeTwelve_modelB_topThirdFixed_length_8_4


theorem degreeTwelve_modelB_topThirdSuffix_length_8_4 :
    (degreeTwelveModelBTopThirdPairedSuffix 8 4 0).length = 3 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_length_8_5 :
    (degreeTwelveModelBTopThirdFixedBranch 8 5).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_8_5 :
    degreeTwelveModelBTopThirdFixedBranch 8 5 = [] :=
  List.eq_nil_of_length_eq_zero
    degreeTwelve_modelB_topThirdFixed_length_8_5


theorem degreeTwelve_modelB_topThirdSuffix_length_8_5 :
    (degreeTwelveModelBTopThirdPairedSuffix 8 5 0).length = 3 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_length_9_3 :
    (degreeTwelveModelBTopThirdFixedBranch 9 3).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_9_3 :
    degreeTwelveModelBTopThirdFixedBranch 9 3 = [] :=
  List.eq_nil_of_length_eq_zero
    degreeTwelve_modelB_topThirdFixed_length_9_3


theorem degreeTwelve_modelB_topThirdSuffix_length_9_3 :
    (degreeTwelveModelBTopThirdPairedSuffix 9 3 0).length = 3 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_length_9_4 :
    (degreeTwelveModelBTopThirdFixedBranch 9 4).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_9_4 :
    degreeTwelveModelBTopThirdFixedBranch 9 4 = [] :=
  List.eq_nil_of_length_eq_zero
    degreeTwelve_modelB_topThirdFixed_length_9_4


theorem degreeTwelve_modelB_topThirdSuffix_length_9_4 :
    (degreeTwelveModelBTopThirdPairedSuffix 9 4 0).length = 3 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_length_9_5 :
    (degreeTwelveModelBTopThirdFixedBranch 9 5).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_9_5 :
    degreeTwelveModelBTopThirdFixedBranch 9 5 = [] :=
  List.eq_nil_of_length_eq_zero
    degreeTwelve_modelB_topThirdFixed_length_9_5


theorem degreeTwelve_modelB_topThirdSuffix_length_9_5 :
    (degreeTwelveModelBTopThirdPairedSuffix 9 5 0).length = 3 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_length_11_3 :
    (degreeTwelveModelBTopThirdFixedBranch 11 3).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_11_3 :
    degreeTwelveModelBTopThirdFixedBranch 11 3 = [] :=
  List.eq_nil_of_length_eq_zero
    degreeTwelve_modelB_topThirdFixed_length_11_3


theorem degreeTwelve_modelB_topThirdSuffix_length_11_3 :
    (degreeTwelveModelBTopThirdPairedSuffix 11 3 0).length = 3 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_length_11_5 :
    (degreeTwelveModelBTopThirdFixedBranch 11 5).length = 0 := by rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_11_5 :
    degreeTwelveModelBTopThirdFixedBranch 11 5 = [] :=
  List.eq_nil_of_length_eq_zero
    degreeTwelve_modelB_topThirdFixed_length_11_5


theorem degreeTwelve_modelB_topThirdSuffix_length_11_5 :
    (degreeTwelveModelBTopThirdPairedSuffix 11 5 0).length = 3 := by rfl

theorem degreeTwelve_modelB_topSecondPaired_length_3_2 :
    (degreeTwelveModelBTopSecondPairedBranch 3 2).length = 0 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_3_4 :
    (degreeTwelveModelBTopSecondPairedBranch 3 4).length = 10 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_3_5 :
    (degreeTwelveModelBTopSecondPairedBranch 3 5).length = 0 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_3_6 :
    (degreeTwelveModelBTopSecondPairedBranch 3 6).length = 3 := by
  rw [degreeTwelve_modelB_topThird_cover 3 6 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topThirdFixed_length_3_6,
    degreeTwelve_modelB_topThirdSuffix_length_3_6]

theorem degreeTwelve_modelB_topSecondPaired_length_3_7 :
    (degreeTwelveModelBTopSecondPairedBranch 3 7).length = 3 := by
  rw [degreeTwelve_modelB_topThird_cover 3 7 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topThirdFixed_length_3_7,
    degreeTwelve_modelB_topThirdSuffix_length_3_7]

theorem degreeTwelve_modelB_topSecondPaired_length_3_8 :
    (degreeTwelveModelBTopSecondPairedBranch 3 8).length = 3 := by
  rw [degreeTwelve_modelB_topThird_cover 3 8 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topThirdFixed_length_3_8,
    degreeTwelve_modelB_topThirdSuffix_length_3_8]

theorem degreeTwelve_modelB_topSecondPaired_length_3_9 :
    (degreeTwelveModelBTopSecondPairedBranch 3 9).length = 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_3_10 :
    (degreeTwelveModelBTopSecondPairedBranch 3 10).length = 3 := by
  rw [degreeTwelve_modelB_topThird_cover 3 10 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topThirdFixed_length_3_10,
    degreeTwelve_modelB_topThirdSuffix_length_3_10]

theorem degreeTwelve_modelB_topSecondPaired_length_3_11 :
    (degreeTwelveModelBTopSecondPairedBranch 3 11).length = 3 := by
  rw [degreeTwelve_modelB_topThird_cover 3 11 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topThirdFixed_length_3_11,
    degreeTwelve_modelB_topThirdSuffix_length_3_11]

theorem degreeTwelve_modelB_topSecondPaired_length_4_2 :
    (degreeTwelveModelBTopSecondPairedBranch 4 2).length = 0 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_4_3 :
    (degreeTwelveModelBTopSecondPairedBranch 4 3).length = 0 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_4_5 :
    (degreeTwelveModelBTopSecondPairedBranch 4 5).length = 10 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_4_6 :
    (degreeTwelveModelBTopSecondPairedBranch 4 6).length = 3 := by
  rw [degreeTwelve_modelB_topThird_cover 4 6 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topThirdFixed_length_4_6,
    degreeTwelve_modelB_topThirdSuffix_length_4_6]

theorem degreeTwelve_modelB_topSecondPaired_length_4_7 :
    (degreeTwelveModelBTopSecondPairedBranch 4 7).length = 3 := by
  rw [degreeTwelve_modelB_topThird_cover 4 7 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topThirdFixed_length_4_7,
    degreeTwelve_modelB_topThirdSuffix_length_4_7]

theorem degreeTwelve_modelB_topSecondPaired_length_4_8 :
    (degreeTwelveModelBTopSecondPairedBranch 4 8).length = 3 := by
  rw [degreeTwelve_modelB_topThird_cover 4 8 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topThirdFixed_length_4_8,
    degreeTwelve_modelB_topThirdSuffix_length_4_8]

theorem degreeTwelve_modelB_topSecondPaired_length_4_9 :
    (degreeTwelveModelBTopSecondPairedBranch 4 9).length = 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_4_10 :
    (degreeTwelveModelBTopSecondPairedBranch 4 10).length = 3 := by
  rw [degreeTwelve_modelB_topThird_cover 4 10 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topThirdFixed_length_4_10,
    degreeTwelve_modelB_topThirdSuffix_length_4_10]

theorem degreeTwelve_modelB_topSecondPaired_length_4_11 :
    (degreeTwelveModelBTopSecondPairedBranch 4 11).length = 3 := by
  rw [degreeTwelve_modelB_topThird_cover 4 11 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topThirdFixed_length_4_11,
    degreeTwelve_modelB_topThirdSuffix_length_4_11]

theorem degreeTwelve_modelB_topSecondPaired_length_5_2 :
    (degreeTwelveModelBTopSecondPairedBranch 5 2).length = 0 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_5_3 :
    (degreeTwelveModelBTopSecondPairedBranch 5 3).length = 10 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_5_4 :
    (degreeTwelveModelBTopSecondPairedBranch 5 4).length = 0 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_5_6 :
    (degreeTwelveModelBTopSecondPairedBranch 5 6).length = 3 := by
  rw [degreeTwelve_modelB_topThird_cover 5 6 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topThirdFixed_length_5_6,
    degreeTwelve_modelB_topThirdSuffix_length_5_6]

theorem degreeTwelve_modelB_topSecondPaired_length_5_7 :
    (degreeTwelveModelBTopSecondPairedBranch 5 7).length = 3 := by
  rw [degreeTwelve_modelB_topThird_cover 5 7 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topThirdFixed_length_5_7,
    degreeTwelve_modelB_topThirdSuffix_length_5_7]

theorem degreeTwelve_modelB_topSecondPaired_length_5_8 :
    (degreeTwelveModelBTopSecondPairedBranch 5 8).length = 3 := by
  rw [degreeTwelve_modelB_topThird_cover 5 8 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topThirdFixed_length_5_8,
    degreeTwelve_modelB_topThirdSuffix_length_5_8]

theorem degreeTwelve_modelB_topSecondPaired_length_5_9 :
    (degreeTwelveModelBTopSecondPairedBranch 5 9).length = 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_5_10 :
    (degreeTwelveModelBTopSecondPairedBranch 5 10).length = 3 := by
  rw [degreeTwelve_modelB_topThird_cover 5 10 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topThirdFixed_length_5_10,
    degreeTwelve_modelB_topThirdSuffix_length_5_10]

theorem degreeTwelve_modelB_topSecondPaired_length_5_11 :
    (degreeTwelveModelBTopSecondPairedBranch 5 11).length = 3 := by
  rw [degreeTwelve_modelB_topThird_cover 5 11 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topThirdFixed_length_5_11,
    degreeTwelve_modelB_topThirdSuffix_length_5_11]

theorem degreeTwelve_modelB_topSecondPaired_length_6_2 :
    (degreeTwelveModelBTopSecondPairedBranch 6 2).length = 0 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_6_3 :
    (degreeTwelveModelBTopSecondPairedBranch 6 3).length = 3 := by
  rw [degreeTwelve_modelB_topThird_cover 6 3 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topThirdFixed_length_6_3,
    degreeTwelve_modelB_topThirdSuffix_length_6_3]

theorem degreeTwelve_modelB_topSecondPaired_length_6_4 :
    (degreeTwelveModelBTopSecondPairedBranch 6 4).length = 3 := by
  rw [degreeTwelve_modelB_topThird_cover 6 4 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topThirdFixed_length_6_4,
    degreeTwelve_modelB_topThirdSuffix_length_6_4]

theorem degreeTwelve_modelB_topSecondPaired_length_6_5 :
    (degreeTwelveModelBTopSecondPairedBranch 6 5).length = 3 := by
  rw [degreeTwelve_modelB_topThird_cover 6 5 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topThirdFixed_length_6_5,
    degreeTwelve_modelB_topThirdSuffix_length_6_5]

theorem degreeTwelve_modelB_topSecondPaired_length_6_7 :
    (degreeTwelveModelBTopSecondPairedBranch 6 7).length = 10 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_6_8 :
    (degreeTwelveModelBTopSecondPairedBranch 6 8).length = 0 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_6_9 :
    (degreeTwelveModelBTopSecondPairedBranch 6 9).length = 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_6_10 :
    (degreeTwelveModelBTopSecondPairedBranch 6 10).length = 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_6_11 :
    (degreeTwelveModelBTopSecondPairedBranch 6 11).length = 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_7_2 :
    (degreeTwelveModelBTopSecondPairedBranch 7 2).length = 0 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_7_3 :
    (degreeTwelveModelBTopSecondPairedBranch 7 3).length = 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_7_4 :
    (degreeTwelveModelBTopSecondPairedBranch 7 4).length = 3 := by
  rw [degreeTwelve_modelB_topThird_cover 7 4 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topThirdFixed_length_7_4,
    degreeTwelve_modelB_topThirdSuffix_length_7_4]

theorem degreeTwelve_modelB_topSecondPaired_length_7_5 :
    (degreeTwelveModelBTopSecondPairedBranch 7 5).length = 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_7_6 :
    (degreeTwelveModelBTopSecondPairedBranch 7 6).length = 0 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_7_8 :
    (degreeTwelveModelBTopSecondPairedBranch 7 8).length = 10 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_7_9 :
    (degreeTwelveModelBTopSecondPairedBranch 7 9).length = 3 := by
  rw [degreeTwelve_modelB_topThird_cover 7 9 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topThirdFixed_length_7_9,
    degreeTwelve_modelB_topThirdSuffix_length_7_9]

theorem degreeTwelve_modelB_topSecondPaired_length_7_10 :
    (degreeTwelveModelBTopSecondPairedBranch 7 10).length = 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_7_11 :
    (degreeTwelveModelBTopSecondPairedBranch 7 11).length = 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_8_2 :
    (degreeTwelveModelBTopSecondPairedBranch 8 2).length = 0 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_8_3 :
    (degreeTwelveModelBTopSecondPairedBranch 8 3).length = 3 := by
  rw [degreeTwelve_modelB_topThird_cover 8 3 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topThirdFixed_length_8_3,
    degreeTwelve_modelB_topThirdSuffix_length_8_3]

theorem degreeTwelve_modelB_topSecondPaired_length_8_4 :
    (degreeTwelveModelBTopSecondPairedBranch 8 4).length = 3 := by
  rw [degreeTwelve_modelB_topThird_cover 8 4 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topThirdFixed_length_8_4,
    degreeTwelve_modelB_topThirdSuffix_length_8_4]

theorem degreeTwelve_modelB_topSecondPaired_length_8_5 :
    (degreeTwelveModelBTopSecondPairedBranch 8 5).length = 3 := by
  rw [degreeTwelve_modelB_topThird_cover 8 5 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topThirdFixed_length_8_5,
    degreeTwelve_modelB_topThirdSuffix_length_8_5]

theorem degreeTwelve_modelB_topSecondPaired_length_8_6 :
    (degreeTwelveModelBTopSecondPairedBranch 8 6).length = 10 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_8_7 :
    (degreeTwelveModelBTopSecondPairedBranch 8 7).length = 0 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_8_9 :
    (degreeTwelveModelBTopSecondPairedBranch 8 9).length = 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_8_10 :
    (degreeTwelveModelBTopSecondPairedBranch 8 10).length = 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_8_11 :
    (degreeTwelveModelBTopSecondPairedBranch 8 11).length = 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_9_2 :
    (degreeTwelveModelBTopSecondPairedBranch 9 2).length = 0 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_9_3 :
    (degreeTwelveModelBTopSecondPairedBranch 9 3).length = 3 := by
  rw [degreeTwelve_modelB_topThird_cover 9 3 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topThirdFixed_length_9_3,
    degreeTwelve_modelB_topThirdSuffix_length_9_3]

theorem degreeTwelve_modelB_topSecondPaired_length_9_4 :
    (degreeTwelveModelBTopSecondPairedBranch 9 4).length = 3 := by
  rw [degreeTwelve_modelB_topThird_cover 9 4 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topThirdFixed_length_9_4,
    degreeTwelve_modelB_topThirdSuffix_length_9_4]

theorem degreeTwelve_modelB_topSecondPaired_length_9_5 :
    (degreeTwelveModelBTopSecondPairedBranch 9 5).length = 3 := by
  rw [degreeTwelve_modelB_topThird_cover 9 5 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topThirdFixed_length_9_5,
    degreeTwelve_modelB_topThirdSuffix_length_9_5]

theorem degreeTwelve_modelB_topSecondPaired_length_9_6 :
    (degreeTwelveModelBTopSecondPairedBranch 9 6).length = 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_9_7 :
    (degreeTwelveModelBTopSecondPairedBranch 9 7).length = 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_9_8 :
    (degreeTwelveModelBTopSecondPairedBranch 9 8).length = 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_9_10 :
    (degreeTwelveModelBTopSecondPairedBranch 9 10).length = 10 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_9_11 :
    (degreeTwelveModelBTopSecondPairedBranch 9 11).length = 0 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_10_2 :
    (degreeTwelveModelBTopSecondPairedBranch 10 2).length = 0 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_10_3 :
    (degreeTwelveModelBTopSecondPairedBranch 10 3).length = 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_10_4 :
    (degreeTwelveModelBTopSecondPairedBranch 10 4).length = 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_10_5 :
    (degreeTwelveModelBTopSecondPairedBranch 10 5).length = 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_10_6 :
    (degreeTwelveModelBTopSecondPairedBranch 10 6).length = 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_10_7 :
    (degreeTwelveModelBTopSecondPairedBranch 10 7).length = 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_10_8 :
    (degreeTwelveModelBTopSecondPairedBranch 10 8).length = 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_10_9 :
    (degreeTwelveModelBTopSecondPairedBranch 10 9).length = 0 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_10_11 :
    (degreeTwelveModelBTopSecondPairedBranch 10 11).length = 10 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_11_2 :
    (degreeTwelveModelBTopSecondPairedBranch 11 2).length = 0 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_11_3 :
    (degreeTwelveModelBTopSecondPairedBranch 11 3).length = 3 := by
  rw [degreeTwelve_modelB_topThird_cover 11 3 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topThirdFixed_length_11_3,
    degreeTwelve_modelB_topThirdSuffix_length_11_3]

theorem degreeTwelve_modelB_topSecondPaired_length_11_4 :
    (degreeTwelveModelBTopSecondPairedBranch 11 4).length = 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_11_5 :
    (degreeTwelveModelBTopSecondPairedBranch 11 5).length = 3 := by
  rw [degreeTwelve_modelB_topThird_cover 11 5 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topThirdFixed_length_11_5,
    degreeTwelve_modelB_topThirdSuffix_length_11_5]

theorem degreeTwelve_modelB_topSecondPaired_length_11_6 :
    (degreeTwelveModelBTopSecondPairedBranch 11 6).length = 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_11_7 :
    (degreeTwelveModelBTopSecondPairedBranch 11 7).length = 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_11_8 :
    (degreeTwelveModelBTopSecondPairedBranch 11 8).length = 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_11_9 :
    (degreeTwelveModelBTopSecondPairedBranch 11 9).length = 10 := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_length_11_10 :
    (degreeTwelveModelBTopSecondPairedBranch 11 10).length = 0 := by
  rfl

theorem degreeTwelve_modelB_topSecondFixed_length_3 :
    (degreeTwelveModelBTopSecondFixedBranch 3).length = 10 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_3_0 :
    degreeTwelveModelBTopSecondPairedSuffix 3 0 =
      degreeTwelveModelBTopSecondPairedBranch 3 2 ++
        degreeTwelveModelBTopSecondPairedSuffix 3 1 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_3_1 :
    degreeTwelveModelBTopSecondPairedSuffix 3 1 =
      degreeTwelveModelBTopSecondPairedBranch 3 4 ++
        degreeTwelveModelBTopSecondPairedSuffix 3 2 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_3_2 :
    degreeTwelveModelBTopSecondPairedSuffix 3 2 =
      degreeTwelveModelBTopSecondPairedBranch 3 5 ++
        degreeTwelveModelBTopSecondPairedSuffix 3 3 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_3_3 :
    degreeTwelveModelBTopSecondPairedSuffix 3 3 =
      degreeTwelveModelBTopSecondPairedBranch 3 6 ++
        degreeTwelveModelBTopSecondPairedSuffix 3 4 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_3_4 :
    degreeTwelveModelBTopSecondPairedSuffix 3 4 =
      degreeTwelveModelBTopSecondPairedBranch 3 7 ++
        degreeTwelveModelBTopSecondPairedSuffix 3 5 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_3_5 :
    degreeTwelveModelBTopSecondPairedSuffix 3 5 =
      degreeTwelveModelBTopSecondPairedBranch 3 8 ++
        degreeTwelveModelBTopSecondPairedSuffix 3 6 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_3_6 :
    degreeTwelveModelBTopSecondPairedSuffix 3 6 =
      degreeTwelveModelBTopSecondPairedBranch 3 9 ++
        degreeTwelveModelBTopSecondPairedSuffix 3 7 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_3_7 :
    degreeTwelveModelBTopSecondPairedSuffix 3 7 =
      degreeTwelveModelBTopSecondPairedBranch 3 10 ++
        degreeTwelveModelBTopSecondPairedSuffix 3 8 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_3_8 :
    degreeTwelveModelBTopSecondPairedSuffix 3 8 =
      degreeTwelveModelBTopSecondPairedBranch 3 11 ++
        degreeTwelveModelBTopSecondPairedSuffix 3 9 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_3_9 :
    (degreeTwelveModelBTopSecondPairedSuffix 3 9).length = 0 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_3_8 :
    (degreeTwelveModelBTopSecondPairedSuffix 3 8).length = 3 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_3_8,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_3_11,
    degreeTwelve_modelB_topSecondLengthSuffix_length_3_9]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_3_7 :
    (degreeTwelveModelBTopSecondPairedSuffix 3 7).length = 6 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_3_7,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_3_10,
    degreeTwelve_modelB_topSecondLengthSuffix_length_3_8]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_3_6 :
    (degreeTwelveModelBTopSecondPairedSuffix 3 6).length = 9 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_3_6,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_3_9,
    degreeTwelve_modelB_topSecondLengthSuffix_length_3_7]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_3_5 :
    (degreeTwelveModelBTopSecondPairedSuffix 3 5).length = 12 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_3_5,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_3_8,
    degreeTwelve_modelB_topSecondLengthSuffix_length_3_6]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_3_4 :
    (degreeTwelveModelBTopSecondPairedSuffix 3 4).length = 15 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_3_4,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_3_7,
    degreeTwelve_modelB_topSecondLengthSuffix_length_3_5]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_3_3 :
    (degreeTwelveModelBTopSecondPairedSuffix 3 3).length = 18 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_3_3,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_3_6,
    degreeTwelve_modelB_topSecondLengthSuffix_length_3_4]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_3_2 :
    (degreeTwelveModelBTopSecondPairedSuffix 3 2).length = 18 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_3_2,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_3_5,
    degreeTwelve_modelB_topSecondLengthSuffix_length_3_3]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_3_1 :
    (degreeTwelveModelBTopSecondPairedSuffix 3 1).length = 28 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_3_1,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_3_4,
    degreeTwelve_modelB_topSecondLengthSuffix_length_3_2]

theorem degreeTwelve_modelB_topSecondSuffix_length_3 :
    (degreeTwelveModelBTopSecondPairedSuffix 3 0).length = 28 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_3_0,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_3_2,
    degreeTwelve_modelB_topSecondLengthSuffix_length_3_1]

theorem degreeTwelve_modelB_pairedRootBranch_length_3 :
    (degreeTwelveModelBPairedRootBranch 3).length = 38 := by
  rw [degreeTwelve_modelB_topSecond_cover 3 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topSecondFixed_length_3,
    degreeTwelve_modelB_topSecondSuffix_length_3]

theorem degreeTwelve_modelB_topSecondFixed_length_4 :
    (degreeTwelveModelBTopSecondFixedBranch 4).length = 10 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_4_0 :
    degreeTwelveModelBTopSecondPairedSuffix 4 0 =
      degreeTwelveModelBTopSecondPairedBranch 4 2 ++
        degreeTwelveModelBTopSecondPairedSuffix 4 1 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_4_1 :
    degreeTwelveModelBTopSecondPairedSuffix 4 1 =
      degreeTwelveModelBTopSecondPairedBranch 4 3 ++
        degreeTwelveModelBTopSecondPairedSuffix 4 2 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_4_2 :
    degreeTwelveModelBTopSecondPairedSuffix 4 2 =
      degreeTwelveModelBTopSecondPairedBranch 4 5 ++
        degreeTwelveModelBTopSecondPairedSuffix 4 3 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_4_3 :
    degreeTwelveModelBTopSecondPairedSuffix 4 3 =
      degreeTwelveModelBTopSecondPairedBranch 4 6 ++
        degreeTwelveModelBTopSecondPairedSuffix 4 4 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_4_4 :
    degreeTwelveModelBTopSecondPairedSuffix 4 4 =
      degreeTwelveModelBTopSecondPairedBranch 4 7 ++
        degreeTwelveModelBTopSecondPairedSuffix 4 5 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_4_5 :
    degreeTwelveModelBTopSecondPairedSuffix 4 5 =
      degreeTwelveModelBTopSecondPairedBranch 4 8 ++
        degreeTwelveModelBTopSecondPairedSuffix 4 6 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_4_6 :
    degreeTwelveModelBTopSecondPairedSuffix 4 6 =
      degreeTwelveModelBTopSecondPairedBranch 4 9 ++
        degreeTwelveModelBTopSecondPairedSuffix 4 7 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_4_7 :
    degreeTwelveModelBTopSecondPairedSuffix 4 7 =
      degreeTwelveModelBTopSecondPairedBranch 4 10 ++
        degreeTwelveModelBTopSecondPairedSuffix 4 8 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_4_8 :
    degreeTwelveModelBTopSecondPairedSuffix 4 8 =
      degreeTwelveModelBTopSecondPairedBranch 4 11 ++
        degreeTwelveModelBTopSecondPairedSuffix 4 9 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_4_9 :
    (degreeTwelveModelBTopSecondPairedSuffix 4 9).length = 0 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_4_8 :
    (degreeTwelveModelBTopSecondPairedSuffix 4 8).length = 3 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_4_8,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_4_11,
    degreeTwelve_modelB_topSecondLengthSuffix_length_4_9]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_4_7 :
    (degreeTwelveModelBTopSecondPairedSuffix 4 7).length = 6 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_4_7,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_4_10,
    degreeTwelve_modelB_topSecondLengthSuffix_length_4_8]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_4_6 :
    (degreeTwelveModelBTopSecondPairedSuffix 4 6).length = 9 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_4_6,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_4_9,
    degreeTwelve_modelB_topSecondLengthSuffix_length_4_7]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_4_5 :
    (degreeTwelveModelBTopSecondPairedSuffix 4 5).length = 12 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_4_5,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_4_8,
    degreeTwelve_modelB_topSecondLengthSuffix_length_4_6]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_4_4 :
    (degreeTwelveModelBTopSecondPairedSuffix 4 4).length = 15 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_4_4,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_4_7,
    degreeTwelve_modelB_topSecondLengthSuffix_length_4_5]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_4_3 :
    (degreeTwelveModelBTopSecondPairedSuffix 4 3).length = 18 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_4_3,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_4_6,
    degreeTwelve_modelB_topSecondLengthSuffix_length_4_4]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_4_2 :
    (degreeTwelveModelBTopSecondPairedSuffix 4 2).length = 28 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_4_2,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_4_5,
    degreeTwelve_modelB_topSecondLengthSuffix_length_4_3]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_4_1 :
    (degreeTwelveModelBTopSecondPairedSuffix 4 1).length = 28 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_4_1,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_4_3,
    degreeTwelve_modelB_topSecondLengthSuffix_length_4_2]

theorem degreeTwelve_modelB_topSecondSuffix_length_4 :
    (degreeTwelveModelBTopSecondPairedSuffix 4 0).length = 28 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_4_0,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_4_2,
    degreeTwelve_modelB_topSecondLengthSuffix_length_4_1]

theorem degreeTwelve_modelB_pairedRootBranch_length_4 :
    (degreeTwelveModelBPairedRootBranch 4).length = 38 := by
  rw [degreeTwelve_modelB_topSecond_cover 4 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topSecondFixed_length_4,
    degreeTwelve_modelB_topSecondSuffix_length_4]

theorem degreeTwelve_modelB_topSecondFixed_length_5 :
    (degreeTwelveModelBTopSecondFixedBranch 5).length = 10 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_5_0 :
    degreeTwelveModelBTopSecondPairedSuffix 5 0 =
      degreeTwelveModelBTopSecondPairedBranch 5 2 ++
        degreeTwelveModelBTopSecondPairedSuffix 5 1 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_5_1 :
    degreeTwelveModelBTopSecondPairedSuffix 5 1 =
      degreeTwelveModelBTopSecondPairedBranch 5 3 ++
        degreeTwelveModelBTopSecondPairedSuffix 5 2 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_5_2 :
    degreeTwelveModelBTopSecondPairedSuffix 5 2 =
      degreeTwelveModelBTopSecondPairedBranch 5 4 ++
        degreeTwelveModelBTopSecondPairedSuffix 5 3 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_5_3 :
    degreeTwelveModelBTopSecondPairedSuffix 5 3 =
      degreeTwelveModelBTopSecondPairedBranch 5 6 ++
        degreeTwelveModelBTopSecondPairedSuffix 5 4 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_5_4 :
    degreeTwelveModelBTopSecondPairedSuffix 5 4 =
      degreeTwelveModelBTopSecondPairedBranch 5 7 ++
        degreeTwelveModelBTopSecondPairedSuffix 5 5 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_5_5 :
    degreeTwelveModelBTopSecondPairedSuffix 5 5 =
      degreeTwelveModelBTopSecondPairedBranch 5 8 ++
        degreeTwelveModelBTopSecondPairedSuffix 5 6 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_5_6 :
    degreeTwelveModelBTopSecondPairedSuffix 5 6 =
      degreeTwelveModelBTopSecondPairedBranch 5 9 ++
        degreeTwelveModelBTopSecondPairedSuffix 5 7 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_5_7 :
    degreeTwelveModelBTopSecondPairedSuffix 5 7 =
      degreeTwelveModelBTopSecondPairedBranch 5 10 ++
        degreeTwelveModelBTopSecondPairedSuffix 5 8 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_5_8 :
    degreeTwelveModelBTopSecondPairedSuffix 5 8 =
      degreeTwelveModelBTopSecondPairedBranch 5 11 ++
        degreeTwelveModelBTopSecondPairedSuffix 5 9 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_5_9 :
    (degreeTwelveModelBTopSecondPairedSuffix 5 9).length = 0 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_5_8 :
    (degreeTwelveModelBTopSecondPairedSuffix 5 8).length = 3 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_5_8,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_5_11,
    degreeTwelve_modelB_topSecondLengthSuffix_length_5_9]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_5_7 :
    (degreeTwelveModelBTopSecondPairedSuffix 5 7).length = 6 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_5_7,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_5_10,
    degreeTwelve_modelB_topSecondLengthSuffix_length_5_8]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_5_6 :
    (degreeTwelveModelBTopSecondPairedSuffix 5 6).length = 9 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_5_6,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_5_9,
    degreeTwelve_modelB_topSecondLengthSuffix_length_5_7]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_5_5 :
    (degreeTwelveModelBTopSecondPairedSuffix 5 5).length = 12 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_5_5,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_5_8,
    degreeTwelve_modelB_topSecondLengthSuffix_length_5_6]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_5_4 :
    (degreeTwelveModelBTopSecondPairedSuffix 5 4).length = 15 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_5_4,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_5_7,
    degreeTwelve_modelB_topSecondLengthSuffix_length_5_5]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_5_3 :
    (degreeTwelveModelBTopSecondPairedSuffix 5 3).length = 18 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_5_3,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_5_6,
    degreeTwelve_modelB_topSecondLengthSuffix_length_5_4]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_5_2 :
    (degreeTwelveModelBTopSecondPairedSuffix 5 2).length = 18 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_5_2,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_5_4,
    degreeTwelve_modelB_topSecondLengthSuffix_length_5_3]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_5_1 :
    (degreeTwelveModelBTopSecondPairedSuffix 5 1).length = 28 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_5_1,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_5_3,
    degreeTwelve_modelB_topSecondLengthSuffix_length_5_2]

theorem degreeTwelve_modelB_topSecondSuffix_length_5 :
    (degreeTwelveModelBTopSecondPairedSuffix 5 0).length = 28 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_5_0,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_5_2,
    degreeTwelve_modelB_topSecondLengthSuffix_length_5_1]

theorem degreeTwelve_modelB_pairedRootBranch_length_5 :
    (degreeTwelveModelBPairedRootBranch 5).length = 38 := by
  rw [degreeTwelve_modelB_topSecond_cover 5 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topSecondFixed_length_5,
    degreeTwelve_modelB_topSecondSuffix_length_5]

theorem degreeTwelve_modelB_topSecondFixed_length_6 :
    (degreeTwelveModelBTopSecondFixedBranch 6).length = 10 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_6_0 :
    degreeTwelveModelBTopSecondPairedSuffix 6 0 =
      degreeTwelveModelBTopSecondPairedBranch 6 2 ++
        degreeTwelveModelBTopSecondPairedSuffix 6 1 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_6_1 :
    degreeTwelveModelBTopSecondPairedSuffix 6 1 =
      degreeTwelveModelBTopSecondPairedBranch 6 3 ++
        degreeTwelveModelBTopSecondPairedSuffix 6 2 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_6_2 :
    degreeTwelveModelBTopSecondPairedSuffix 6 2 =
      degreeTwelveModelBTopSecondPairedBranch 6 4 ++
        degreeTwelveModelBTopSecondPairedSuffix 6 3 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_6_3 :
    degreeTwelveModelBTopSecondPairedSuffix 6 3 =
      degreeTwelveModelBTopSecondPairedBranch 6 5 ++
        degreeTwelveModelBTopSecondPairedSuffix 6 4 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_6_4 :
    degreeTwelveModelBTopSecondPairedSuffix 6 4 =
      degreeTwelveModelBTopSecondPairedBranch 6 7 ++
        degreeTwelveModelBTopSecondPairedSuffix 6 5 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_6_5 :
    degreeTwelveModelBTopSecondPairedSuffix 6 5 =
      degreeTwelveModelBTopSecondPairedBranch 6 8 ++
        degreeTwelveModelBTopSecondPairedSuffix 6 6 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_6_6 :
    degreeTwelveModelBTopSecondPairedSuffix 6 6 =
      degreeTwelveModelBTopSecondPairedBranch 6 9 ++
        degreeTwelveModelBTopSecondPairedSuffix 6 7 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_6_7 :
    degreeTwelveModelBTopSecondPairedSuffix 6 7 =
      degreeTwelveModelBTopSecondPairedBranch 6 10 ++
        degreeTwelveModelBTopSecondPairedSuffix 6 8 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_6_8 :
    degreeTwelveModelBTopSecondPairedSuffix 6 8 =
      degreeTwelveModelBTopSecondPairedBranch 6 11 ++
        degreeTwelveModelBTopSecondPairedSuffix 6 9 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_6_9 :
    (degreeTwelveModelBTopSecondPairedSuffix 6 9).length = 0 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_6_8 :
    (degreeTwelveModelBTopSecondPairedSuffix 6 8).length = 3 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_6_8,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_6_11,
    degreeTwelve_modelB_topSecondLengthSuffix_length_6_9]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_6_7 :
    (degreeTwelveModelBTopSecondPairedSuffix 6 7).length = 6 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_6_7,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_6_10,
    degreeTwelve_modelB_topSecondLengthSuffix_length_6_8]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_6_6 :
    (degreeTwelveModelBTopSecondPairedSuffix 6 6).length = 9 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_6_6,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_6_9,
    degreeTwelve_modelB_topSecondLengthSuffix_length_6_7]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_6_5 :
    (degreeTwelveModelBTopSecondPairedSuffix 6 5).length = 9 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_6_5,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_6_8,
    degreeTwelve_modelB_topSecondLengthSuffix_length_6_6]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_6_4 :
    (degreeTwelveModelBTopSecondPairedSuffix 6 4).length = 19 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_6_4,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_6_7,
    degreeTwelve_modelB_topSecondLengthSuffix_length_6_5]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_6_3 :
    (degreeTwelveModelBTopSecondPairedSuffix 6 3).length = 22 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_6_3,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_6_5,
    degreeTwelve_modelB_topSecondLengthSuffix_length_6_4]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_6_2 :
    (degreeTwelveModelBTopSecondPairedSuffix 6 2).length = 25 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_6_2,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_6_4,
    degreeTwelve_modelB_topSecondLengthSuffix_length_6_3]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_6_1 :
    (degreeTwelveModelBTopSecondPairedSuffix 6 1).length = 28 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_6_1,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_6_3,
    degreeTwelve_modelB_topSecondLengthSuffix_length_6_2]

theorem degreeTwelve_modelB_topSecondSuffix_length_6 :
    (degreeTwelveModelBTopSecondPairedSuffix 6 0).length = 28 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_6_0,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_6_2,
    degreeTwelve_modelB_topSecondLengthSuffix_length_6_1]

theorem degreeTwelve_modelB_pairedRootBranch_length_6 :
    (degreeTwelveModelBPairedRootBranch 6).length = 38 := by
  rw [degreeTwelve_modelB_topSecond_cover 6 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topSecondFixed_length_6,
    degreeTwelve_modelB_topSecondSuffix_length_6]

theorem degreeTwelve_modelB_topSecondFixed_length_7 :
    (degreeTwelveModelBTopSecondFixedBranch 7).length = 10 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_7_0 :
    degreeTwelveModelBTopSecondPairedSuffix 7 0 =
      degreeTwelveModelBTopSecondPairedBranch 7 2 ++
        degreeTwelveModelBTopSecondPairedSuffix 7 1 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_7_1 :
    degreeTwelveModelBTopSecondPairedSuffix 7 1 =
      degreeTwelveModelBTopSecondPairedBranch 7 3 ++
        degreeTwelveModelBTopSecondPairedSuffix 7 2 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_7_2 :
    degreeTwelveModelBTopSecondPairedSuffix 7 2 =
      degreeTwelveModelBTopSecondPairedBranch 7 4 ++
        degreeTwelveModelBTopSecondPairedSuffix 7 3 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_7_3 :
    degreeTwelveModelBTopSecondPairedSuffix 7 3 =
      degreeTwelveModelBTopSecondPairedBranch 7 5 ++
        degreeTwelveModelBTopSecondPairedSuffix 7 4 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_7_4 :
    degreeTwelveModelBTopSecondPairedSuffix 7 4 =
      degreeTwelveModelBTopSecondPairedBranch 7 6 ++
        degreeTwelveModelBTopSecondPairedSuffix 7 5 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_7_5 :
    degreeTwelveModelBTopSecondPairedSuffix 7 5 =
      degreeTwelveModelBTopSecondPairedBranch 7 8 ++
        degreeTwelveModelBTopSecondPairedSuffix 7 6 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_7_6 :
    degreeTwelveModelBTopSecondPairedSuffix 7 6 =
      degreeTwelveModelBTopSecondPairedBranch 7 9 ++
        degreeTwelveModelBTopSecondPairedSuffix 7 7 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_7_7 :
    degreeTwelveModelBTopSecondPairedSuffix 7 7 =
      degreeTwelveModelBTopSecondPairedBranch 7 10 ++
        degreeTwelveModelBTopSecondPairedSuffix 7 8 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_7_8 :
    degreeTwelveModelBTopSecondPairedSuffix 7 8 =
      degreeTwelveModelBTopSecondPairedBranch 7 11 ++
        degreeTwelveModelBTopSecondPairedSuffix 7 9 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_7_9 :
    (degreeTwelveModelBTopSecondPairedSuffix 7 9).length = 0 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_7_8 :
    (degreeTwelveModelBTopSecondPairedSuffix 7 8).length = 3 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_7_8,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_7_11,
    degreeTwelve_modelB_topSecondLengthSuffix_length_7_9]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_7_7 :
    (degreeTwelveModelBTopSecondPairedSuffix 7 7).length = 6 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_7_7,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_7_10,
    degreeTwelve_modelB_topSecondLengthSuffix_length_7_8]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_7_6 :
    (degreeTwelveModelBTopSecondPairedSuffix 7 6).length = 9 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_7_6,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_7_9,
    degreeTwelve_modelB_topSecondLengthSuffix_length_7_7]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_7_5 :
    (degreeTwelveModelBTopSecondPairedSuffix 7 5).length = 19 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_7_5,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_7_8,
    degreeTwelve_modelB_topSecondLengthSuffix_length_7_6]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_7_4 :
    (degreeTwelveModelBTopSecondPairedSuffix 7 4).length = 19 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_7_4,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_7_6,
    degreeTwelve_modelB_topSecondLengthSuffix_length_7_5]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_7_3 :
    (degreeTwelveModelBTopSecondPairedSuffix 7 3).length = 22 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_7_3,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_7_5,
    degreeTwelve_modelB_topSecondLengthSuffix_length_7_4]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_7_2 :
    (degreeTwelveModelBTopSecondPairedSuffix 7 2).length = 25 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_7_2,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_7_4,
    degreeTwelve_modelB_topSecondLengthSuffix_length_7_3]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_7_1 :
    (degreeTwelveModelBTopSecondPairedSuffix 7 1).length = 28 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_7_1,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_7_3,
    degreeTwelve_modelB_topSecondLengthSuffix_length_7_2]

theorem degreeTwelve_modelB_topSecondSuffix_length_7 :
    (degreeTwelveModelBTopSecondPairedSuffix 7 0).length = 28 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_7_0,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_7_2,
    degreeTwelve_modelB_topSecondLengthSuffix_length_7_1]

theorem degreeTwelve_modelB_pairedRootBranch_length_7 :
    (degreeTwelveModelBPairedRootBranch 7).length = 38 := by
  rw [degreeTwelve_modelB_topSecond_cover 7 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topSecondFixed_length_7,
    degreeTwelve_modelB_topSecondSuffix_length_7]

theorem degreeTwelve_modelB_topSecondFixed_length_8 :
    (degreeTwelveModelBTopSecondFixedBranch 8).length = 10 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_8_0 :
    degreeTwelveModelBTopSecondPairedSuffix 8 0 =
      degreeTwelveModelBTopSecondPairedBranch 8 2 ++
        degreeTwelveModelBTopSecondPairedSuffix 8 1 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_8_1 :
    degreeTwelveModelBTopSecondPairedSuffix 8 1 =
      degreeTwelveModelBTopSecondPairedBranch 8 3 ++
        degreeTwelveModelBTopSecondPairedSuffix 8 2 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_8_2 :
    degreeTwelveModelBTopSecondPairedSuffix 8 2 =
      degreeTwelveModelBTopSecondPairedBranch 8 4 ++
        degreeTwelveModelBTopSecondPairedSuffix 8 3 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_8_3 :
    degreeTwelveModelBTopSecondPairedSuffix 8 3 =
      degreeTwelveModelBTopSecondPairedBranch 8 5 ++
        degreeTwelveModelBTopSecondPairedSuffix 8 4 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_8_4 :
    degreeTwelveModelBTopSecondPairedSuffix 8 4 =
      degreeTwelveModelBTopSecondPairedBranch 8 6 ++
        degreeTwelveModelBTopSecondPairedSuffix 8 5 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_8_5 :
    degreeTwelveModelBTopSecondPairedSuffix 8 5 =
      degreeTwelveModelBTopSecondPairedBranch 8 7 ++
        degreeTwelveModelBTopSecondPairedSuffix 8 6 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_8_6 :
    degreeTwelveModelBTopSecondPairedSuffix 8 6 =
      degreeTwelveModelBTopSecondPairedBranch 8 9 ++
        degreeTwelveModelBTopSecondPairedSuffix 8 7 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_8_7 :
    degreeTwelveModelBTopSecondPairedSuffix 8 7 =
      degreeTwelveModelBTopSecondPairedBranch 8 10 ++
        degreeTwelveModelBTopSecondPairedSuffix 8 8 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_8_8 :
    degreeTwelveModelBTopSecondPairedSuffix 8 8 =
      degreeTwelveModelBTopSecondPairedBranch 8 11 ++
        degreeTwelveModelBTopSecondPairedSuffix 8 9 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_8_9 :
    (degreeTwelveModelBTopSecondPairedSuffix 8 9).length = 0 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_8_8 :
    (degreeTwelveModelBTopSecondPairedSuffix 8 8).length = 3 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_8_8,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_8_11,
    degreeTwelve_modelB_topSecondLengthSuffix_length_8_9]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_8_7 :
    (degreeTwelveModelBTopSecondPairedSuffix 8 7).length = 6 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_8_7,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_8_10,
    degreeTwelve_modelB_topSecondLengthSuffix_length_8_8]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_8_6 :
    (degreeTwelveModelBTopSecondPairedSuffix 8 6).length = 9 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_8_6,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_8_9,
    degreeTwelve_modelB_topSecondLengthSuffix_length_8_7]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_8_5 :
    (degreeTwelveModelBTopSecondPairedSuffix 8 5).length = 9 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_8_5,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_8_7,
    degreeTwelve_modelB_topSecondLengthSuffix_length_8_6]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_8_4 :
    (degreeTwelveModelBTopSecondPairedSuffix 8 4).length = 19 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_8_4,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_8_6,
    degreeTwelve_modelB_topSecondLengthSuffix_length_8_5]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_8_3 :
    (degreeTwelveModelBTopSecondPairedSuffix 8 3).length = 22 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_8_3,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_8_5,
    degreeTwelve_modelB_topSecondLengthSuffix_length_8_4]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_8_2 :
    (degreeTwelveModelBTopSecondPairedSuffix 8 2).length = 25 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_8_2,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_8_4,
    degreeTwelve_modelB_topSecondLengthSuffix_length_8_3]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_8_1 :
    (degreeTwelveModelBTopSecondPairedSuffix 8 1).length = 28 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_8_1,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_8_3,
    degreeTwelve_modelB_topSecondLengthSuffix_length_8_2]

theorem degreeTwelve_modelB_topSecondSuffix_length_8 :
    (degreeTwelveModelBTopSecondPairedSuffix 8 0).length = 28 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_8_0,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_8_2,
    degreeTwelve_modelB_topSecondLengthSuffix_length_8_1]

theorem degreeTwelve_modelB_pairedRootBranch_length_8 :
    (degreeTwelveModelBPairedRootBranch 8).length = 38 := by
  rw [degreeTwelve_modelB_topSecond_cover 8 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topSecondFixed_length_8,
    degreeTwelve_modelB_topSecondSuffix_length_8]

theorem degreeTwelve_modelB_topSecondFixed_length_9 :
    (degreeTwelveModelBTopSecondFixedBranch 9).length = 10 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_9_0 :
    degreeTwelveModelBTopSecondPairedSuffix 9 0 =
      degreeTwelveModelBTopSecondPairedBranch 9 2 ++
        degreeTwelveModelBTopSecondPairedSuffix 9 1 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_9_1 :
    degreeTwelveModelBTopSecondPairedSuffix 9 1 =
      degreeTwelveModelBTopSecondPairedBranch 9 3 ++
        degreeTwelveModelBTopSecondPairedSuffix 9 2 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_9_2 :
    degreeTwelveModelBTopSecondPairedSuffix 9 2 =
      degreeTwelveModelBTopSecondPairedBranch 9 4 ++
        degreeTwelveModelBTopSecondPairedSuffix 9 3 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_9_3 :
    degreeTwelveModelBTopSecondPairedSuffix 9 3 =
      degreeTwelveModelBTopSecondPairedBranch 9 5 ++
        degreeTwelveModelBTopSecondPairedSuffix 9 4 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_9_4 :
    degreeTwelveModelBTopSecondPairedSuffix 9 4 =
      degreeTwelveModelBTopSecondPairedBranch 9 6 ++
        degreeTwelveModelBTopSecondPairedSuffix 9 5 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_9_5 :
    degreeTwelveModelBTopSecondPairedSuffix 9 5 =
      degreeTwelveModelBTopSecondPairedBranch 9 7 ++
        degreeTwelveModelBTopSecondPairedSuffix 9 6 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_9_6 :
    degreeTwelveModelBTopSecondPairedSuffix 9 6 =
      degreeTwelveModelBTopSecondPairedBranch 9 8 ++
        degreeTwelveModelBTopSecondPairedSuffix 9 7 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_9_7 :
    degreeTwelveModelBTopSecondPairedSuffix 9 7 =
      degreeTwelveModelBTopSecondPairedBranch 9 10 ++
        degreeTwelveModelBTopSecondPairedSuffix 9 8 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_9_8 :
    degreeTwelveModelBTopSecondPairedSuffix 9 8 =
      degreeTwelveModelBTopSecondPairedBranch 9 11 ++
        degreeTwelveModelBTopSecondPairedSuffix 9 9 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_9_9 :
    (degreeTwelveModelBTopSecondPairedSuffix 9 9).length = 0 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_9_8 :
    (degreeTwelveModelBTopSecondPairedSuffix 9 8).length = 0 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_9_8,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_9_11,
    degreeTwelve_modelB_topSecondLengthSuffix_length_9_9]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_9_7 :
    (degreeTwelveModelBTopSecondPairedSuffix 9 7).length = 10 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_9_7,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_9_10,
    degreeTwelve_modelB_topSecondLengthSuffix_length_9_8]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_9_6 :
    (degreeTwelveModelBTopSecondPairedSuffix 9 6).length = 13 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_9_6,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_9_8,
    degreeTwelve_modelB_topSecondLengthSuffix_length_9_7]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_9_5 :
    (degreeTwelveModelBTopSecondPairedSuffix 9 5).length = 16 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_9_5,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_9_7,
    degreeTwelve_modelB_topSecondLengthSuffix_length_9_6]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_9_4 :
    (degreeTwelveModelBTopSecondPairedSuffix 9 4).length = 19 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_9_4,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_9_6,
    degreeTwelve_modelB_topSecondLengthSuffix_length_9_5]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_9_3 :
    (degreeTwelveModelBTopSecondPairedSuffix 9 3).length = 22 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_9_3,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_9_5,
    degreeTwelve_modelB_topSecondLengthSuffix_length_9_4]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_9_2 :
    (degreeTwelveModelBTopSecondPairedSuffix 9 2).length = 25 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_9_2,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_9_4,
    degreeTwelve_modelB_topSecondLengthSuffix_length_9_3]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_9_1 :
    (degreeTwelveModelBTopSecondPairedSuffix 9 1).length = 28 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_9_1,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_9_3,
    degreeTwelve_modelB_topSecondLengthSuffix_length_9_2]

theorem degreeTwelve_modelB_topSecondSuffix_length_9 :
    (degreeTwelveModelBTopSecondPairedSuffix 9 0).length = 28 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_9_0,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_9_2,
    degreeTwelve_modelB_topSecondLengthSuffix_length_9_1]

theorem degreeTwelve_modelB_pairedRootBranch_length_9 :
    (degreeTwelveModelBPairedRootBranch 9).length = 38 := by
  rw [degreeTwelve_modelB_topSecond_cover 9 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topSecondFixed_length_9,
    degreeTwelve_modelB_topSecondSuffix_length_9]

theorem degreeTwelve_modelB_topSecondFixed_length_10 :
    (degreeTwelveModelBTopSecondFixedBranch 10).length = 10 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_10_0 :
    degreeTwelveModelBTopSecondPairedSuffix 10 0 =
      degreeTwelveModelBTopSecondPairedBranch 10 2 ++
        degreeTwelveModelBTopSecondPairedSuffix 10 1 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_10_1 :
    degreeTwelveModelBTopSecondPairedSuffix 10 1 =
      degreeTwelveModelBTopSecondPairedBranch 10 3 ++
        degreeTwelveModelBTopSecondPairedSuffix 10 2 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_10_2 :
    degreeTwelveModelBTopSecondPairedSuffix 10 2 =
      degreeTwelveModelBTopSecondPairedBranch 10 4 ++
        degreeTwelveModelBTopSecondPairedSuffix 10 3 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_10_3 :
    degreeTwelveModelBTopSecondPairedSuffix 10 3 =
      degreeTwelveModelBTopSecondPairedBranch 10 5 ++
        degreeTwelveModelBTopSecondPairedSuffix 10 4 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_10_4 :
    degreeTwelveModelBTopSecondPairedSuffix 10 4 =
      degreeTwelveModelBTopSecondPairedBranch 10 6 ++
        degreeTwelveModelBTopSecondPairedSuffix 10 5 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_10_5 :
    degreeTwelveModelBTopSecondPairedSuffix 10 5 =
      degreeTwelveModelBTopSecondPairedBranch 10 7 ++
        degreeTwelveModelBTopSecondPairedSuffix 10 6 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_10_6 :
    degreeTwelveModelBTopSecondPairedSuffix 10 6 =
      degreeTwelveModelBTopSecondPairedBranch 10 8 ++
        degreeTwelveModelBTopSecondPairedSuffix 10 7 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_10_7 :
    degreeTwelveModelBTopSecondPairedSuffix 10 7 =
      degreeTwelveModelBTopSecondPairedBranch 10 9 ++
        degreeTwelveModelBTopSecondPairedSuffix 10 8 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_10_8 :
    degreeTwelveModelBTopSecondPairedSuffix 10 8 =
      degreeTwelveModelBTopSecondPairedBranch 10 11 ++
        degreeTwelveModelBTopSecondPairedSuffix 10 9 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_10_9 :
    (degreeTwelveModelBTopSecondPairedSuffix 10 9).length = 0 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_10_8 :
    (degreeTwelveModelBTopSecondPairedSuffix 10 8).length = 10 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_10_8,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_10_11,
    degreeTwelve_modelB_topSecondLengthSuffix_length_10_9]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_10_7 :
    (degreeTwelveModelBTopSecondPairedSuffix 10 7).length = 10 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_10_7,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_10_9,
    degreeTwelve_modelB_topSecondLengthSuffix_length_10_8]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_10_6 :
    (degreeTwelveModelBTopSecondPairedSuffix 10 6).length = 13 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_10_6,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_10_8,
    degreeTwelve_modelB_topSecondLengthSuffix_length_10_7]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_10_5 :
    (degreeTwelveModelBTopSecondPairedSuffix 10 5).length = 16 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_10_5,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_10_7,
    degreeTwelve_modelB_topSecondLengthSuffix_length_10_6]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_10_4 :
    (degreeTwelveModelBTopSecondPairedSuffix 10 4).length = 19 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_10_4,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_10_6,
    degreeTwelve_modelB_topSecondLengthSuffix_length_10_5]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_10_3 :
    (degreeTwelveModelBTopSecondPairedSuffix 10 3).length = 22 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_10_3,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_10_5,
    degreeTwelve_modelB_topSecondLengthSuffix_length_10_4]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_10_2 :
    (degreeTwelveModelBTopSecondPairedSuffix 10 2).length = 25 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_10_2,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_10_4,
    degreeTwelve_modelB_topSecondLengthSuffix_length_10_3]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_10_1 :
    (degreeTwelveModelBTopSecondPairedSuffix 10 1).length = 28 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_10_1,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_10_3,
    degreeTwelve_modelB_topSecondLengthSuffix_length_10_2]

theorem degreeTwelve_modelB_topSecondSuffix_length_10 :
    (degreeTwelveModelBTopSecondPairedSuffix 10 0).length = 28 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_10_0,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_10_2,
    degreeTwelve_modelB_topSecondLengthSuffix_length_10_1]

theorem degreeTwelve_modelB_pairedRootBranch_length_10 :
    (degreeTwelveModelBPairedRootBranch 10).length = 38 := by
  rw [degreeTwelve_modelB_topSecond_cover 10 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topSecondFixed_length_10,
    degreeTwelve_modelB_topSecondSuffix_length_10]

theorem degreeTwelve_modelB_topSecondFixed_length_11 :
    (degreeTwelveModelBTopSecondFixedBranch 11).length = 10 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_11_0 :
    degreeTwelveModelBTopSecondPairedSuffix 11 0 =
      degreeTwelveModelBTopSecondPairedBranch 11 2 ++
        degreeTwelveModelBTopSecondPairedSuffix 11 1 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_11_1 :
    degreeTwelveModelBTopSecondPairedSuffix 11 1 =
      degreeTwelveModelBTopSecondPairedBranch 11 3 ++
        degreeTwelveModelBTopSecondPairedSuffix 11 2 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_11_2 :
    degreeTwelveModelBTopSecondPairedSuffix 11 2 =
      degreeTwelveModelBTopSecondPairedBranch 11 4 ++
        degreeTwelveModelBTopSecondPairedSuffix 11 3 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_11_3 :
    degreeTwelveModelBTopSecondPairedSuffix 11 3 =
      degreeTwelveModelBTopSecondPairedBranch 11 5 ++
        degreeTwelveModelBTopSecondPairedSuffix 11 4 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_11_4 :
    degreeTwelveModelBTopSecondPairedSuffix 11 4 =
      degreeTwelveModelBTopSecondPairedBranch 11 6 ++
        degreeTwelveModelBTopSecondPairedSuffix 11 5 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_11_5 :
    degreeTwelveModelBTopSecondPairedSuffix 11 5 =
      degreeTwelveModelBTopSecondPairedBranch 11 7 ++
        degreeTwelveModelBTopSecondPairedSuffix 11 6 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_11_6 :
    degreeTwelveModelBTopSecondPairedSuffix 11 6 =
      degreeTwelveModelBTopSecondPairedBranch 11 8 ++
        degreeTwelveModelBTopSecondPairedSuffix 11 7 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_11_7 :
    degreeTwelveModelBTopSecondPairedSuffix 11 7 =
      degreeTwelveModelBTopSecondPairedBranch 11 9 ++
        degreeTwelveModelBTopSecondPairedSuffix 11 8 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_cons_11_8 :
    degreeTwelveModelBTopSecondPairedSuffix 11 8 =
      degreeTwelveModelBTopSecondPairedBranch 11 10 ++
        degreeTwelveModelBTopSecondPairedSuffix 11 9 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_11_9 :
    (degreeTwelveModelBTopSecondPairedSuffix 11 9).length = 0 := by rfl

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_11_8 :
    (degreeTwelveModelBTopSecondPairedSuffix 11 8).length = 0 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_11_8,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_11_10,
    degreeTwelve_modelB_topSecondLengthSuffix_length_11_9]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_11_7 :
    (degreeTwelveModelBTopSecondPairedSuffix 11 7).length = 10 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_11_7,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_11_9,
    degreeTwelve_modelB_topSecondLengthSuffix_length_11_8]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_11_6 :
    (degreeTwelveModelBTopSecondPairedSuffix 11 6).length = 13 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_11_6,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_11_8,
    degreeTwelve_modelB_topSecondLengthSuffix_length_11_7]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_11_5 :
    (degreeTwelveModelBTopSecondPairedSuffix 11 5).length = 16 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_11_5,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_11_7,
    degreeTwelve_modelB_topSecondLengthSuffix_length_11_6]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_11_4 :
    (degreeTwelveModelBTopSecondPairedSuffix 11 4).length = 19 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_11_4,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_11_6,
    degreeTwelve_modelB_topSecondLengthSuffix_length_11_5]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_11_3 :
    (degreeTwelveModelBTopSecondPairedSuffix 11 3).length = 22 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_11_3,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_11_5,
    degreeTwelve_modelB_topSecondLengthSuffix_length_11_4]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_11_2 :
    (degreeTwelveModelBTopSecondPairedSuffix 11 2).length = 25 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_11_2,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_11_4,
    degreeTwelve_modelB_topSecondLengthSuffix_length_11_3]

theorem degreeTwelve_modelB_topSecondLengthSuffix_length_11_1 :
    (degreeTwelveModelBTopSecondPairedSuffix 11 1).length = 28 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_11_1,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_11_3,
    degreeTwelve_modelB_topSecondLengthSuffix_length_11_2]

theorem degreeTwelve_modelB_topSecondSuffix_length_11 :
    (degreeTwelveModelBTopSecondPairedSuffix 11 0).length = 28 := by
  rw [degreeTwelve_modelB_topSecondLengthSuffix_cons_11_0,
    List.length_append,
    degreeTwelve_modelB_topSecondPaired_length_11_2,
    degreeTwelve_modelB_topSecondLengthSuffix_length_11_1]

theorem degreeTwelve_modelB_pairedRootBranch_length_11 :
    (degreeTwelveModelBPairedRootBranch 11).length = 38 := by
  rw [degreeTwelve_modelB_topSecond_cover 11 (by rfl) (by rfl),
    List.length_append,
    degreeTwelve_modelB_topSecondFixed_length_11,
    degreeTwelve_modelB_topSecondSuffix_length_11]

theorem degreeTwelve_modelB_pairedRootSuffix_drop_2 :
    (degreeTwelveModelBPairedRootSuffix 2).drop 38 =
      degreeTwelveModelBPairedRootSuffix 3 := by
  rw [degreeTwelve_modelB_pairedRootSuffix_cons_2,
    ← degreeTwelve_modelB_pairedRootBranch_length_3,
    List.drop_append_length]

theorem degreeTwelve_modelB_pairedRootSuffix_drop_3 :
    (degreeTwelveModelBPairedRootSuffix 3).drop 38 =
      degreeTwelveModelBPairedRootSuffix 4 := by
  rw [degreeTwelve_modelB_pairedRootSuffix_cons_3,
    ← degreeTwelve_modelB_pairedRootBranch_length_4,
    List.drop_append_length]

theorem degreeTwelve_modelB_pairedRootSuffix_drop_4 :
    (degreeTwelveModelBPairedRootSuffix 4).drop 38 =
      degreeTwelveModelBPairedRootSuffix 5 := by
  rw [degreeTwelve_modelB_pairedRootSuffix_cons_4,
    ← degreeTwelve_modelB_pairedRootBranch_length_5,
    List.drop_append_length]

theorem degreeTwelve_modelB_pairedRootSuffix_drop_5 :
    (degreeTwelveModelBPairedRootSuffix 5).drop 38 =
      degreeTwelveModelBPairedRootSuffix 6 := by
  rw [degreeTwelve_modelB_pairedRootSuffix_cons_5,
    ← degreeTwelve_modelB_pairedRootBranch_length_6,
    List.drop_append_length]

theorem degreeTwelve_modelB_pairedRootSuffix_drop_6 :
    (degreeTwelveModelBPairedRootSuffix 6).drop 38 =
      degreeTwelveModelBPairedRootSuffix 7 := by
  rw [degreeTwelve_modelB_pairedRootSuffix_cons_6,
    ← degreeTwelve_modelB_pairedRootBranch_length_7,
    List.drop_append_length]

theorem degreeTwelve_modelB_pairedRootSuffix_drop_7 :
    (degreeTwelveModelBPairedRootSuffix 7).drop 38 =
      degreeTwelveModelBPairedRootSuffix 8 := by
  rw [degreeTwelve_modelB_pairedRootSuffix_cons_7,
    ← degreeTwelve_modelB_pairedRootBranch_length_8,
    List.drop_append_length]

theorem degreeTwelve_modelB_pairedRootSuffix_drop_8 :
    (degreeTwelveModelBPairedRootSuffix 8).drop 38 =
      degreeTwelveModelBPairedRootSuffix 9 := by
  rw [degreeTwelve_modelB_pairedRootSuffix_cons_8,
    ← degreeTwelve_modelB_pairedRootBranch_length_9,
    List.drop_append_length]

theorem degreeTwelve_modelB_pairedRootSuffix_drop_9 :
    (degreeTwelveModelBPairedRootSuffix 9).drop 38 =
      degreeTwelveModelBPairedRootSuffix 10 := by
  rw [degreeTwelve_modelB_pairedRootSuffix_cons_9,
    ← degreeTwelve_modelB_pairedRootBranch_length_10,
    List.drop_append_length]

theorem degreeTwelve_modelB_frontier_drop_156 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 156 =
      degreeTwelveModelBPairedRootSuffix 3 := by
  rw [show 156 = 118 + 38 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_drop_118,
    degreeTwelve_modelB_pairedRootSuffix_drop_2]

theorem degreeTwelve_modelB_frontier_drop_194 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 194 =
      degreeTwelveModelBPairedRootSuffix 4 := by
  rw [show 194 = 156 + 38 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_drop_156,
    degreeTwelve_modelB_pairedRootSuffix_drop_3]

theorem degreeTwelve_modelB_frontier_drop_232 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 232 =
      degreeTwelveModelBPairedRootSuffix 5 := by
  rw [show 232 = 194 + 38 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_drop_194,
    degreeTwelve_modelB_pairedRootSuffix_drop_4]

theorem degreeTwelve_modelB_frontier_drop_270 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 270 =
      degreeTwelveModelBPairedRootSuffix 6 := by
  rw [show 270 = 232 + 38 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_drop_232,
    degreeTwelve_modelB_pairedRootSuffix_drop_5]

theorem degreeTwelve_modelB_frontier_drop_308 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 308 =
      degreeTwelveModelBPairedRootSuffix 7 := by
  rw [show 308 = 270 + 38 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_drop_270,
    degreeTwelve_modelB_pairedRootSuffix_drop_6]

theorem degreeTwelve_modelB_frontier_drop_346 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 346 =
      degreeTwelveModelBPairedRootSuffix 8 := by
  rw [show 346 = 308 + 38 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_drop_308,
    degreeTwelve_modelB_pairedRootSuffix_drop_7]

theorem degreeTwelve_modelB_frontier_drop_384 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 384 =
      degreeTwelveModelBPairedRootSuffix 9 := by
  rw [show 384 = 346 + 38 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_drop_346,
    degreeTwelve_modelB_pairedRootSuffix_drop_8]

theorem degreeTwelve_modelB_frontier_drop_422 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 422 =
      degreeTwelveModelBPairedRootSuffix 10 := by
  rw [show 422 = 384 + 38 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_drop_384,
    degreeTwelve_modelB_pairedRootSuffix_drop_9]

/-! Component checkpoints keep every block proof below one branch layer. -/

def degreeTwelveModelBTopSecondCheckpoint
    (c : Fin 12) (k : ℕ) : List (InvolutionFrontierState 12) :=
  degreeTwelveModelBTopSecondPairedSuffix c k ++
    degreeTwelveModelBPairedRootSuffix c.val

theorem degreeTwelve_modelB_topSecondSuffix_cons_3_0 :
    degreeTwelveModelBTopSecondPairedSuffix 3 0 =
      degreeTwelveModelBTopSecondPairedBranch 3 2 ++
        degreeTwelveModelBTopSecondPairedSuffix 3 1 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_3_0 :
    (degreeTwelveModelBTopSecondCheckpoint 3 0).drop 0 =
      degreeTwelveModelBTopSecondCheckpoint 3 1 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_3_0,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_3_2,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_3_1 :
    degreeTwelveModelBTopSecondPairedSuffix 3 1 =
      degreeTwelveModelBTopSecondPairedBranch 3 4 ++
        degreeTwelveModelBTopSecondPairedSuffix 3 2 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_3_1 :
    (degreeTwelveModelBTopSecondCheckpoint 3 1).drop 10 =
      degreeTwelveModelBTopSecondCheckpoint 3 2 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_3_1,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_3_4,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_3_2 :
    degreeTwelveModelBTopSecondPairedSuffix 3 2 =
      degreeTwelveModelBTopSecondPairedBranch 3 5 ++
        degreeTwelveModelBTopSecondPairedSuffix 3 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_3_2 :
    (degreeTwelveModelBTopSecondCheckpoint 3 2).drop 0 =
      degreeTwelveModelBTopSecondCheckpoint 3 3 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_3_2,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_3_5,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_3_3 :
    degreeTwelveModelBTopSecondPairedSuffix 3 3 =
      degreeTwelveModelBTopSecondPairedBranch 3 6 ++
        degreeTwelveModelBTopSecondPairedSuffix 3 4 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_3_3 :
    (degreeTwelveModelBTopSecondCheckpoint 3 3).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 3 4 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_3_3,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_3_6,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_3_4 :
    degreeTwelveModelBTopSecondPairedSuffix 3 4 =
      degreeTwelveModelBTopSecondPairedBranch 3 7 ++
        degreeTwelveModelBTopSecondPairedSuffix 3 5 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_3_4 :
    (degreeTwelveModelBTopSecondCheckpoint 3 4).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 3 5 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_3_4,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_3_7,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_3_5 :
    degreeTwelveModelBTopSecondPairedSuffix 3 5 =
      degreeTwelveModelBTopSecondPairedBranch 3 8 ++
        degreeTwelveModelBTopSecondPairedSuffix 3 6 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_3_5 :
    (degreeTwelveModelBTopSecondCheckpoint 3 5).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 3 6 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_3_5,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_3_8,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_3_6 :
    degreeTwelveModelBTopSecondPairedSuffix 3 6 =
      degreeTwelveModelBTopSecondPairedBranch 3 9 ++
        degreeTwelveModelBTopSecondPairedSuffix 3 7 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_3_6 :
    (degreeTwelveModelBTopSecondCheckpoint 3 6).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 3 7 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_3_6,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_3_9,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_3_7 :
    degreeTwelveModelBTopSecondPairedSuffix 3 7 =
      degreeTwelveModelBTopSecondPairedBranch 3 10 ++
        degreeTwelveModelBTopSecondPairedSuffix 3 8 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_3_7 :
    (degreeTwelveModelBTopSecondCheckpoint 3 7).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 3 8 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_3_7,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_3_10,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_3_8 :
    degreeTwelveModelBTopSecondPairedSuffix 3 8 =
      degreeTwelveModelBTopSecondPairedBranch 3 11 ++
        degreeTwelveModelBTopSecondPairedSuffix 3 9 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_3_8 :
    (degreeTwelveModelBTopSecondCheckpoint 3 8).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 3 9 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_3_8,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_3_11,
    List.drop_append_length]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_3_0 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 128 =
      degreeTwelveModelBTopSecondCheckpoint 3 0 := by
  rw [show 128 = 118 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_drop_118]
  unfold degreeTwelveModelBTopSecondCheckpoint
  change _ = degreeTwelveModelBTopSecondPairedSuffix 3 0 ++
    degreeTwelveModelBPairedRootSuffix 3
  rw [degreeTwelve_modelB_pairedRootSuffix_cons_2,
    degreeTwelve_modelB_topSecond_cover 3 (by rfl) (by rfl),
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondFixed_length_3,
    List.drop_append_length]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_3_1 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 128 =
      degreeTwelveModelBTopSecondCheckpoint 3 1 := by
  rw [show 128 = 128 + 0 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_3_0,
    degreeTwelve_modelB_topSecondCheckpoint_drop_3_0]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_3_2 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 138 =
      degreeTwelveModelBTopSecondCheckpoint 3 2 := by
  rw [show 138 = 128 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_3_1,
    degreeTwelve_modelB_topSecondCheckpoint_drop_3_1]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_3_3 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 138 =
      degreeTwelveModelBTopSecondCheckpoint 3 3 := by
  rw [show 138 = 138 + 0 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_3_2,
    degreeTwelve_modelB_topSecondCheckpoint_drop_3_2]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_3_4 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 141 =
      degreeTwelveModelBTopSecondCheckpoint 3 4 := by
  rw [show 141 = 138 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_3_3,
    degreeTwelve_modelB_topSecondCheckpoint_drop_3_3]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_3_5 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 144 =
      degreeTwelveModelBTopSecondCheckpoint 3 5 := by
  rw [show 144 = 141 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_3_4,
    degreeTwelve_modelB_topSecondCheckpoint_drop_3_4]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_3_6 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 147 =
      degreeTwelveModelBTopSecondCheckpoint 3 6 := by
  rw [show 147 = 144 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_3_5,
    degreeTwelve_modelB_topSecondCheckpoint_drop_3_5]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_3_7 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 150 =
      degreeTwelveModelBTopSecondCheckpoint 3 7 := by
  rw [show 150 = 147 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_3_6,
    degreeTwelve_modelB_topSecondCheckpoint_drop_3_6]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_3_8 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 153 =
      degreeTwelveModelBTopSecondCheckpoint 3 8 := by
  rw [show 153 = 150 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_3_7,
    degreeTwelve_modelB_topSecondCheckpoint_drop_3_7]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_3_9 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 156 =
      degreeTwelveModelBTopSecondCheckpoint 3 9 := by
  rw [show 156 = 153 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_3_8,
    degreeTwelve_modelB_topSecondCheckpoint_drop_3_8]

theorem degreeTwelve_modelB_topSecondSuffix_cons_4_0 :
    degreeTwelveModelBTopSecondPairedSuffix 4 0 =
      degreeTwelveModelBTopSecondPairedBranch 4 2 ++
        degreeTwelveModelBTopSecondPairedSuffix 4 1 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_4_0 :
    (degreeTwelveModelBTopSecondCheckpoint 4 0).drop 0 =
      degreeTwelveModelBTopSecondCheckpoint 4 1 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_4_0,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_4_2,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_4_1 :
    degreeTwelveModelBTopSecondPairedSuffix 4 1 =
      degreeTwelveModelBTopSecondPairedBranch 4 3 ++
        degreeTwelveModelBTopSecondPairedSuffix 4 2 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_4_1 :
    (degreeTwelveModelBTopSecondCheckpoint 4 1).drop 0 =
      degreeTwelveModelBTopSecondCheckpoint 4 2 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_4_1,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_4_3,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_4_2 :
    degreeTwelveModelBTopSecondPairedSuffix 4 2 =
      degreeTwelveModelBTopSecondPairedBranch 4 5 ++
        degreeTwelveModelBTopSecondPairedSuffix 4 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_4_2 :
    (degreeTwelveModelBTopSecondCheckpoint 4 2).drop 10 =
      degreeTwelveModelBTopSecondCheckpoint 4 3 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_4_2,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_4_5,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_4_3 :
    degreeTwelveModelBTopSecondPairedSuffix 4 3 =
      degreeTwelveModelBTopSecondPairedBranch 4 6 ++
        degreeTwelveModelBTopSecondPairedSuffix 4 4 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_4_3 :
    (degreeTwelveModelBTopSecondCheckpoint 4 3).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 4 4 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_4_3,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_4_6,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_4_4 :
    degreeTwelveModelBTopSecondPairedSuffix 4 4 =
      degreeTwelveModelBTopSecondPairedBranch 4 7 ++
        degreeTwelveModelBTopSecondPairedSuffix 4 5 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_4_4 :
    (degreeTwelveModelBTopSecondCheckpoint 4 4).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 4 5 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_4_4,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_4_7,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_4_5 :
    degreeTwelveModelBTopSecondPairedSuffix 4 5 =
      degreeTwelveModelBTopSecondPairedBranch 4 8 ++
        degreeTwelveModelBTopSecondPairedSuffix 4 6 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_4_5 :
    (degreeTwelveModelBTopSecondCheckpoint 4 5).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 4 6 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_4_5,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_4_8,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_4_6 :
    degreeTwelveModelBTopSecondPairedSuffix 4 6 =
      degreeTwelveModelBTopSecondPairedBranch 4 9 ++
        degreeTwelveModelBTopSecondPairedSuffix 4 7 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_4_6 :
    (degreeTwelveModelBTopSecondCheckpoint 4 6).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 4 7 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_4_6,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_4_9,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_4_7 :
    degreeTwelveModelBTopSecondPairedSuffix 4 7 =
      degreeTwelveModelBTopSecondPairedBranch 4 10 ++
        degreeTwelveModelBTopSecondPairedSuffix 4 8 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_4_7 :
    (degreeTwelveModelBTopSecondCheckpoint 4 7).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 4 8 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_4_7,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_4_10,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_4_8 :
    degreeTwelveModelBTopSecondPairedSuffix 4 8 =
      degreeTwelveModelBTopSecondPairedBranch 4 11 ++
        degreeTwelveModelBTopSecondPairedSuffix 4 9 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_4_8 :
    (degreeTwelveModelBTopSecondCheckpoint 4 8).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 4 9 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_4_8,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_4_11,
    List.drop_append_length]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_4_0 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 166 =
      degreeTwelveModelBTopSecondCheckpoint 4 0 := by
  rw [show 166 = 156 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_drop_156]
  unfold degreeTwelveModelBTopSecondCheckpoint
  change _ = degreeTwelveModelBTopSecondPairedSuffix 4 0 ++
    degreeTwelveModelBPairedRootSuffix 4
  rw [degreeTwelve_modelB_pairedRootSuffix_cons_3,
    degreeTwelve_modelB_topSecond_cover 4 (by rfl) (by rfl),
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondFixed_length_4,
    List.drop_append_length]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_4_1 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 166 =
      degreeTwelveModelBTopSecondCheckpoint 4 1 := by
  rw [show 166 = 166 + 0 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_4_0,
    degreeTwelve_modelB_topSecondCheckpoint_drop_4_0]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_4_2 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 166 =
      degreeTwelveModelBTopSecondCheckpoint 4 2 := by
  rw [show 166 = 166 + 0 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_4_1,
    degreeTwelve_modelB_topSecondCheckpoint_drop_4_1]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_4_3 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 176 =
      degreeTwelveModelBTopSecondCheckpoint 4 3 := by
  rw [show 176 = 166 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_4_2,
    degreeTwelve_modelB_topSecondCheckpoint_drop_4_2]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_4_4 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 179 =
      degreeTwelveModelBTopSecondCheckpoint 4 4 := by
  rw [show 179 = 176 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_4_3,
    degreeTwelve_modelB_topSecondCheckpoint_drop_4_3]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_4_5 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 182 =
      degreeTwelveModelBTopSecondCheckpoint 4 5 := by
  rw [show 182 = 179 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_4_4,
    degreeTwelve_modelB_topSecondCheckpoint_drop_4_4]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_4_6 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 185 =
      degreeTwelveModelBTopSecondCheckpoint 4 6 := by
  rw [show 185 = 182 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_4_5,
    degreeTwelve_modelB_topSecondCheckpoint_drop_4_5]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_4_7 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 188 =
      degreeTwelveModelBTopSecondCheckpoint 4 7 := by
  rw [show 188 = 185 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_4_6,
    degreeTwelve_modelB_topSecondCheckpoint_drop_4_6]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_4_8 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 191 =
      degreeTwelveModelBTopSecondCheckpoint 4 8 := by
  rw [show 191 = 188 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_4_7,
    degreeTwelve_modelB_topSecondCheckpoint_drop_4_7]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_4_9 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 194 =
      degreeTwelveModelBTopSecondCheckpoint 4 9 := by
  rw [show 194 = 191 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_4_8,
    degreeTwelve_modelB_topSecondCheckpoint_drop_4_8]

theorem degreeTwelve_modelB_topSecondSuffix_cons_5_0 :
    degreeTwelveModelBTopSecondPairedSuffix 5 0 =
      degreeTwelveModelBTopSecondPairedBranch 5 2 ++
        degreeTwelveModelBTopSecondPairedSuffix 5 1 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_5_0 :
    (degreeTwelveModelBTopSecondCheckpoint 5 0).drop 0 =
      degreeTwelveModelBTopSecondCheckpoint 5 1 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_5_0,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_5_2,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_5_1 :
    degreeTwelveModelBTopSecondPairedSuffix 5 1 =
      degreeTwelveModelBTopSecondPairedBranch 5 3 ++
        degreeTwelveModelBTopSecondPairedSuffix 5 2 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_5_1 :
    (degreeTwelveModelBTopSecondCheckpoint 5 1).drop 10 =
      degreeTwelveModelBTopSecondCheckpoint 5 2 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_5_1,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_5_3,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_5_2 :
    degreeTwelveModelBTopSecondPairedSuffix 5 2 =
      degreeTwelveModelBTopSecondPairedBranch 5 4 ++
        degreeTwelveModelBTopSecondPairedSuffix 5 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_5_2 :
    (degreeTwelveModelBTopSecondCheckpoint 5 2).drop 0 =
      degreeTwelveModelBTopSecondCheckpoint 5 3 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_5_2,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_5_4,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_5_3 :
    degreeTwelveModelBTopSecondPairedSuffix 5 3 =
      degreeTwelveModelBTopSecondPairedBranch 5 6 ++
        degreeTwelveModelBTopSecondPairedSuffix 5 4 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_5_3 :
    (degreeTwelveModelBTopSecondCheckpoint 5 3).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 5 4 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_5_3,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_5_6,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_5_4 :
    degreeTwelveModelBTopSecondPairedSuffix 5 4 =
      degreeTwelveModelBTopSecondPairedBranch 5 7 ++
        degreeTwelveModelBTopSecondPairedSuffix 5 5 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_5_4 :
    (degreeTwelveModelBTopSecondCheckpoint 5 4).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 5 5 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_5_4,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_5_7,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_5_5 :
    degreeTwelveModelBTopSecondPairedSuffix 5 5 =
      degreeTwelveModelBTopSecondPairedBranch 5 8 ++
        degreeTwelveModelBTopSecondPairedSuffix 5 6 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_5_5 :
    (degreeTwelveModelBTopSecondCheckpoint 5 5).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 5 6 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_5_5,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_5_8,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_5_6 :
    degreeTwelveModelBTopSecondPairedSuffix 5 6 =
      degreeTwelveModelBTopSecondPairedBranch 5 9 ++
        degreeTwelveModelBTopSecondPairedSuffix 5 7 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_5_6 :
    (degreeTwelveModelBTopSecondCheckpoint 5 6).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 5 7 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_5_6,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_5_9,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_5_7 :
    degreeTwelveModelBTopSecondPairedSuffix 5 7 =
      degreeTwelveModelBTopSecondPairedBranch 5 10 ++
        degreeTwelveModelBTopSecondPairedSuffix 5 8 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_5_7 :
    (degreeTwelveModelBTopSecondCheckpoint 5 7).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 5 8 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_5_7,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_5_10,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_5_8 :
    degreeTwelveModelBTopSecondPairedSuffix 5 8 =
      degreeTwelveModelBTopSecondPairedBranch 5 11 ++
        degreeTwelveModelBTopSecondPairedSuffix 5 9 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_5_8 :
    (degreeTwelveModelBTopSecondCheckpoint 5 8).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 5 9 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_5_8,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_5_11,
    List.drop_append_length]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_5_0 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 204 =
      degreeTwelveModelBTopSecondCheckpoint 5 0 := by
  rw [show 204 = 194 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_drop_194]
  unfold degreeTwelveModelBTopSecondCheckpoint
  change _ = degreeTwelveModelBTopSecondPairedSuffix 5 0 ++
    degreeTwelveModelBPairedRootSuffix 5
  rw [degreeTwelve_modelB_pairedRootSuffix_cons_4,
    degreeTwelve_modelB_topSecond_cover 5 (by rfl) (by rfl),
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondFixed_length_5,
    List.drop_append_length]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_5_1 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 204 =
      degreeTwelveModelBTopSecondCheckpoint 5 1 := by
  rw [show 204 = 204 + 0 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_5_0,
    degreeTwelve_modelB_topSecondCheckpoint_drop_5_0]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_5_2 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 214 =
      degreeTwelveModelBTopSecondCheckpoint 5 2 := by
  rw [show 214 = 204 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_5_1,
    degreeTwelve_modelB_topSecondCheckpoint_drop_5_1]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_5_3 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 214 =
      degreeTwelveModelBTopSecondCheckpoint 5 3 := by
  rw [show 214 = 214 + 0 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_5_2,
    degreeTwelve_modelB_topSecondCheckpoint_drop_5_2]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_5_4 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 217 =
      degreeTwelveModelBTopSecondCheckpoint 5 4 := by
  rw [show 217 = 214 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_5_3,
    degreeTwelve_modelB_topSecondCheckpoint_drop_5_3]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_5_5 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 220 =
      degreeTwelveModelBTopSecondCheckpoint 5 5 := by
  rw [show 220 = 217 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_5_4,
    degreeTwelve_modelB_topSecondCheckpoint_drop_5_4]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_5_6 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 223 =
      degreeTwelveModelBTopSecondCheckpoint 5 6 := by
  rw [show 223 = 220 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_5_5,
    degreeTwelve_modelB_topSecondCheckpoint_drop_5_5]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_5_7 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 226 =
      degreeTwelveModelBTopSecondCheckpoint 5 7 := by
  rw [show 226 = 223 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_5_6,
    degreeTwelve_modelB_topSecondCheckpoint_drop_5_6]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_5_8 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 229 =
      degreeTwelveModelBTopSecondCheckpoint 5 8 := by
  rw [show 229 = 226 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_5_7,
    degreeTwelve_modelB_topSecondCheckpoint_drop_5_7]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_5_9 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 232 =
      degreeTwelveModelBTopSecondCheckpoint 5 9 := by
  rw [show 232 = 229 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_5_8,
    degreeTwelve_modelB_topSecondCheckpoint_drop_5_8]

theorem degreeTwelve_modelB_topSecondSuffix_cons_6_0 :
    degreeTwelveModelBTopSecondPairedSuffix 6 0 =
      degreeTwelveModelBTopSecondPairedBranch 6 2 ++
        degreeTwelveModelBTopSecondPairedSuffix 6 1 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_6_0 :
    (degreeTwelveModelBTopSecondCheckpoint 6 0).drop 0 =
      degreeTwelveModelBTopSecondCheckpoint 6 1 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_6_0,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_6_2,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_6_1 :
    degreeTwelveModelBTopSecondPairedSuffix 6 1 =
      degreeTwelveModelBTopSecondPairedBranch 6 3 ++
        degreeTwelveModelBTopSecondPairedSuffix 6 2 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_6_1 :
    (degreeTwelveModelBTopSecondCheckpoint 6 1).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 6 2 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_6_1,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_6_3,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_6_2 :
    degreeTwelveModelBTopSecondPairedSuffix 6 2 =
      degreeTwelveModelBTopSecondPairedBranch 6 4 ++
        degreeTwelveModelBTopSecondPairedSuffix 6 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_6_2 :
    (degreeTwelveModelBTopSecondCheckpoint 6 2).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 6 3 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_6_2,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_6_4,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_6_3 :
    degreeTwelveModelBTopSecondPairedSuffix 6 3 =
      degreeTwelveModelBTopSecondPairedBranch 6 5 ++
        degreeTwelveModelBTopSecondPairedSuffix 6 4 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_6_3 :
    (degreeTwelveModelBTopSecondCheckpoint 6 3).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 6 4 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_6_3,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_6_5,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_6_4 :
    degreeTwelveModelBTopSecondPairedSuffix 6 4 =
      degreeTwelveModelBTopSecondPairedBranch 6 7 ++
        degreeTwelveModelBTopSecondPairedSuffix 6 5 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_6_4 :
    (degreeTwelveModelBTopSecondCheckpoint 6 4).drop 10 =
      degreeTwelveModelBTopSecondCheckpoint 6 5 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_6_4,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_6_7,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_6_5 :
    degreeTwelveModelBTopSecondPairedSuffix 6 5 =
      degreeTwelveModelBTopSecondPairedBranch 6 8 ++
        degreeTwelveModelBTopSecondPairedSuffix 6 6 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_6_5 :
    (degreeTwelveModelBTopSecondCheckpoint 6 5).drop 0 =
      degreeTwelveModelBTopSecondCheckpoint 6 6 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_6_5,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_6_8,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_6_6 :
    degreeTwelveModelBTopSecondPairedSuffix 6 6 =
      degreeTwelveModelBTopSecondPairedBranch 6 9 ++
        degreeTwelveModelBTopSecondPairedSuffix 6 7 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_6_6 :
    (degreeTwelveModelBTopSecondCheckpoint 6 6).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 6 7 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_6_6,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_6_9,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_6_7 :
    degreeTwelveModelBTopSecondPairedSuffix 6 7 =
      degreeTwelveModelBTopSecondPairedBranch 6 10 ++
        degreeTwelveModelBTopSecondPairedSuffix 6 8 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_6_7 :
    (degreeTwelveModelBTopSecondCheckpoint 6 7).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 6 8 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_6_7,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_6_10,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_6_8 :
    degreeTwelveModelBTopSecondPairedSuffix 6 8 =
      degreeTwelveModelBTopSecondPairedBranch 6 11 ++
        degreeTwelveModelBTopSecondPairedSuffix 6 9 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_6_8 :
    (degreeTwelveModelBTopSecondCheckpoint 6 8).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 6 9 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_6_8,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_6_11,
    List.drop_append_length]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_6_0 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 242 =
      degreeTwelveModelBTopSecondCheckpoint 6 0 := by
  rw [show 242 = 232 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_drop_232]
  unfold degreeTwelveModelBTopSecondCheckpoint
  change _ = degreeTwelveModelBTopSecondPairedSuffix 6 0 ++
    degreeTwelveModelBPairedRootSuffix 6
  rw [degreeTwelve_modelB_pairedRootSuffix_cons_5,
    degreeTwelve_modelB_topSecond_cover 6 (by rfl) (by rfl),
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondFixed_length_6,
    List.drop_append_length]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_6_1 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 242 =
      degreeTwelveModelBTopSecondCheckpoint 6 1 := by
  rw [show 242 = 242 + 0 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_6_0,
    degreeTwelve_modelB_topSecondCheckpoint_drop_6_0]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_6_2 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 245 =
      degreeTwelveModelBTopSecondCheckpoint 6 2 := by
  rw [show 245 = 242 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_6_1,
    degreeTwelve_modelB_topSecondCheckpoint_drop_6_1]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_6_3 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 248 =
      degreeTwelveModelBTopSecondCheckpoint 6 3 := by
  rw [show 248 = 245 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_6_2,
    degreeTwelve_modelB_topSecondCheckpoint_drop_6_2]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_6_4 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 251 =
      degreeTwelveModelBTopSecondCheckpoint 6 4 := by
  rw [show 251 = 248 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_6_3,
    degreeTwelve_modelB_topSecondCheckpoint_drop_6_3]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_6_5 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 261 =
      degreeTwelveModelBTopSecondCheckpoint 6 5 := by
  rw [show 261 = 251 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_6_4,
    degreeTwelve_modelB_topSecondCheckpoint_drop_6_4]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_6_6 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 261 =
      degreeTwelveModelBTopSecondCheckpoint 6 6 := by
  rw [show 261 = 261 + 0 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_6_5,
    degreeTwelve_modelB_topSecondCheckpoint_drop_6_5]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_6_7 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 264 =
      degreeTwelveModelBTopSecondCheckpoint 6 7 := by
  rw [show 264 = 261 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_6_6,
    degreeTwelve_modelB_topSecondCheckpoint_drop_6_6]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_6_8 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 267 =
      degreeTwelveModelBTopSecondCheckpoint 6 8 := by
  rw [show 267 = 264 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_6_7,
    degreeTwelve_modelB_topSecondCheckpoint_drop_6_7]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_6_9 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 270 =
      degreeTwelveModelBTopSecondCheckpoint 6 9 := by
  rw [show 270 = 267 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_6_8,
    degreeTwelve_modelB_topSecondCheckpoint_drop_6_8]

theorem degreeTwelve_modelB_topSecondSuffix_cons_7_0 :
    degreeTwelveModelBTopSecondPairedSuffix 7 0 =
      degreeTwelveModelBTopSecondPairedBranch 7 2 ++
        degreeTwelveModelBTopSecondPairedSuffix 7 1 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_7_0 :
    (degreeTwelveModelBTopSecondCheckpoint 7 0).drop 0 =
      degreeTwelveModelBTopSecondCheckpoint 7 1 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_7_0,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_7_2,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_7_1 :
    degreeTwelveModelBTopSecondPairedSuffix 7 1 =
      degreeTwelveModelBTopSecondPairedBranch 7 3 ++
        degreeTwelveModelBTopSecondPairedSuffix 7 2 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_7_1 :
    (degreeTwelveModelBTopSecondCheckpoint 7 1).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 7 2 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_7_1,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_7_3,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_7_2 :
    degreeTwelveModelBTopSecondPairedSuffix 7 2 =
      degreeTwelveModelBTopSecondPairedBranch 7 4 ++
        degreeTwelveModelBTopSecondPairedSuffix 7 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_7_2 :
    (degreeTwelveModelBTopSecondCheckpoint 7 2).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 7 3 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_7_2,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_7_4,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_7_3 :
    degreeTwelveModelBTopSecondPairedSuffix 7 3 =
      degreeTwelveModelBTopSecondPairedBranch 7 5 ++
        degreeTwelveModelBTopSecondPairedSuffix 7 4 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_7_3 :
    (degreeTwelveModelBTopSecondCheckpoint 7 3).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 7 4 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_7_3,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_7_5,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_7_4 :
    degreeTwelveModelBTopSecondPairedSuffix 7 4 =
      degreeTwelveModelBTopSecondPairedBranch 7 6 ++
        degreeTwelveModelBTopSecondPairedSuffix 7 5 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_7_4 :
    (degreeTwelveModelBTopSecondCheckpoint 7 4).drop 0 =
      degreeTwelveModelBTopSecondCheckpoint 7 5 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_7_4,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_7_6,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_7_5 :
    degreeTwelveModelBTopSecondPairedSuffix 7 5 =
      degreeTwelveModelBTopSecondPairedBranch 7 8 ++
        degreeTwelveModelBTopSecondPairedSuffix 7 6 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_7_5 :
    (degreeTwelveModelBTopSecondCheckpoint 7 5).drop 10 =
      degreeTwelveModelBTopSecondCheckpoint 7 6 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_7_5,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_7_8,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_7_6 :
    degreeTwelveModelBTopSecondPairedSuffix 7 6 =
      degreeTwelveModelBTopSecondPairedBranch 7 9 ++
        degreeTwelveModelBTopSecondPairedSuffix 7 7 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_7_6 :
    (degreeTwelveModelBTopSecondCheckpoint 7 6).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 7 7 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_7_6,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_7_9,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_7_7 :
    degreeTwelveModelBTopSecondPairedSuffix 7 7 =
      degreeTwelveModelBTopSecondPairedBranch 7 10 ++
        degreeTwelveModelBTopSecondPairedSuffix 7 8 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_7_7 :
    (degreeTwelveModelBTopSecondCheckpoint 7 7).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 7 8 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_7_7,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_7_10,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_7_8 :
    degreeTwelveModelBTopSecondPairedSuffix 7 8 =
      degreeTwelveModelBTopSecondPairedBranch 7 11 ++
        degreeTwelveModelBTopSecondPairedSuffix 7 9 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_7_8 :
    (degreeTwelveModelBTopSecondCheckpoint 7 8).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 7 9 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_7_8,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_7_11,
    List.drop_append_length]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_7_0 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 280 =
      degreeTwelveModelBTopSecondCheckpoint 7 0 := by
  rw [show 280 = 270 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_drop_270]
  unfold degreeTwelveModelBTopSecondCheckpoint
  change _ = degreeTwelveModelBTopSecondPairedSuffix 7 0 ++
    degreeTwelveModelBPairedRootSuffix 7
  rw [degreeTwelve_modelB_pairedRootSuffix_cons_6,
    degreeTwelve_modelB_topSecond_cover 7 (by rfl) (by rfl),
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondFixed_length_7,
    List.drop_append_length]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_7_1 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 280 =
      degreeTwelveModelBTopSecondCheckpoint 7 1 := by
  rw [show 280 = 280 + 0 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_7_0,
    degreeTwelve_modelB_topSecondCheckpoint_drop_7_0]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_7_2 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 283 =
      degreeTwelveModelBTopSecondCheckpoint 7 2 := by
  rw [show 283 = 280 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_7_1,
    degreeTwelve_modelB_topSecondCheckpoint_drop_7_1]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_7_3 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 286 =
      degreeTwelveModelBTopSecondCheckpoint 7 3 := by
  rw [show 286 = 283 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_7_2,
    degreeTwelve_modelB_topSecondCheckpoint_drop_7_2]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_7_4 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 289 =
      degreeTwelveModelBTopSecondCheckpoint 7 4 := by
  rw [show 289 = 286 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_7_3,
    degreeTwelve_modelB_topSecondCheckpoint_drop_7_3]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_7_5 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 289 =
      degreeTwelveModelBTopSecondCheckpoint 7 5 := by
  rw [show 289 = 289 + 0 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_7_4,
    degreeTwelve_modelB_topSecondCheckpoint_drop_7_4]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_7_6 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 299 =
      degreeTwelveModelBTopSecondCheckpoint 7 6 := by
  rw [show 299 = 289 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_7_5,
    degreeTwelve_modelB_topSecondCheckpoint_drop_7_5]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_7_7 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 302 =
      degreeTwelveModelBTopSecondCheckpoint 7 7 := by
  rw [show 302 = 299 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_7_6,
    degreeTwelve_modelB_topSecondCheckpoint_drop_7_6]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_7_8 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 305 =
      degreeTwelveModelBTopSecondCheckpoint 7 8 := by
  rw [show 305 = 302 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_7_7,
    degreeTwelve_modelB_topSecondCheckpoint_drop_7_7]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_7_9 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 308 =
      degreeTwelveModelBTopSecondCheckpoint 7 9 := by
  rw [show 308 = 305 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_7_8,
    degreeTwelve_modelB_topSecondCheckpoint_drop_7_8]

theorem degreeTwelve_modelB_topSecondSuffix_cons_8_0 :
    degreeTwelveModelBTopSecondPairedSuffix 8 0 =
      degreeTwelveModelBTopSecondPairedBranch 8 2 ++
        degreeTwelveModelBTopSecondPairedSuffix 8 1 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_8_0 :
    (degreeTwelveModelBTopSecondCheckpoint 8 0).drop 0 =
      degreeTwelveModelBTopSecondCheckpoint 8 1 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_8_0,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_8_2,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_8_1 :
    degreeTwelveModelBTopSecondPairedSuffix 8 1 =
      degreeTwelveModelBTopSecondPairedBranch 8 3 ++
        degreeTwelveModelBTopSecondPairedSuffix 8 2 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_8_1 :
    (degreeTwelveModelBTopSecondCheckpoint 8 1).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 8 2 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_8_1,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_8_3,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_8_2 :
    degreeTwelveModelBTopSecondPairedSuffix 8 2 =
      degreeTwelveModelBTopSecondPairedBranch 8 4 ++
        degreeTwelveModelBTopSecondPairedSuffix 8 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_8_2 :
    (degreeTwelveModelBTopSecondCheckpoint 8 2).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 8 3 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_8_2,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_8_4,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_8_3 :
    degreeTwelveModelBTopSecondPairedSuffix 8 3 =
      degreeTwelveModelBTopSecondPairedBranch 8 5 ++
        degreeTwelveModelBTopSecondPairedSuffix 8 4 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_8_3 :
    (degreeTwelveModelBTopSecondCheckpoint 8 3).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 8 4 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_8_3,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_8_5,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_8_4 :
    degreeTwelveModelBTopSecondPairedSuffix 8 4 =
      degreeTwelveModelBTopSecondPairedBranch 8 6 ++
        degreeTwelveModelBTopSecondPairedSuffix 8 5 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_8_4 :
    (degreeTwelveModelBTopSecondCheckpoint 8 4).drop 10 =
      degreeTwelveModelBTopSecondCheckpoint 8 5 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_8_4,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_8_6,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_8_5 :
    degreeTwelveModelBTopSecondPairedSuffix 8 5 =
      degreeTwelveModelBTopSecondPairedBranch 8 7 ++
        degreeTwelveModelBTopSecondPairedSuffix 8 6 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_8_5 :
    (degreeTwelveModelBTopSecondCheckpoint 8 5).drop 0 =
      degreeTwelveModelBTopSecondCheckpoint 8 6 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_8_5,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_8_7,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_8_6 :
    degreeTwelveModelBTopSecondPairedSuffix 8 6 =
      degreeTwelveModelBTopSecondPairedBranch 8 9 ++
        degreeTwelveModelBTopSecondPairedSuffix 8 7 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_8_6 :
    (degreeTwelveModelBTopSecondCheckpoint 8 6).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 8 7 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_8_6,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_8_9,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_8_7 :
    degreeTwelveModelBTopSecondPairedSuffix 8 7 =
      degreeTwelveModelBTopSecondPairedBranch 8 10 ++
        degreeTwelveModelBTopSecondPairedSuffix 8 8 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_8_7 :
    (degreeTwelveModelBTopSecondCheckpoint 8 7).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 8 8 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_8_7,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_8_10,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_8_8 :
    degreeTwelveModelBTopSecondPairedSuffix 8 8 =
      degreeTwelveModelBTopSecondPairedBranch 8 11 ++
        degreeTwelveModelBTopSecondPairedSuffix 8 9 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_8_8 :
    (degreeTwelveModelBTopSecondCheckpoint 8 8).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 8 9 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_8_8,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_8_11,
    List.drop_append_length]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_8_0 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 318 =
      degreeTwelveModelBTopSecondCheckpoint 8 0 := by
  rw [show 318 = 308 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_drop_308]
  unfold degreeTwelveModelBTopSecondCheckpoint
  change _ = degreeTwelveModelBTopSecondPairedSuffix 8 0 ++
    degreeTwelveModelBPairedRootSuffix 8
  rw [degreeTwelve_modelB_pairedRootSuffix_cons_7,
    degreeTwelve_modelB_topSecond_cover 8 (by rfl) (by rfl),
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondFixed_length_8,
    List.drop_append_length]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_8_1 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 318 =
      degreeTwelveModelBTopSecondCheckpoint 8 1 := by
  rw [show 318 = 318 + 0 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_8_0,
    degreeTwelve_modelB_topSecondCheckpoint_drop_8_0]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_8_2 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 321 =
      degreeTwelveModelBTopSecondCheckpoint 8 2 := by
  rw [show 321 = 318 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_8_1,
    degreeTwelve_modelB_topSecondCheckpoint_drop_8_1]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_8_3 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 324 =
      degreeTwelveModelBTopSecondCheckpoint 8 3 := by
  rw [show 324 = 321 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_8_2,
    degreeTwelve_modelB_topSecondCheckpoint_drop_8_2]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_8_4 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 327 =
      degreeTwelveModelBTopSecondCheckpoint 8 4 := by
  rw [show 327 = 324 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_8_3,
    degreeTwelve_modelB_topSecondCheckpoint_drop_8_3]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_8_5 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 337 =
      degreeTwelveModelBTopSecondCheckpoint 8 5 := by
  rw [show 337 = 327 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_8_4,
    degreeTwelve_modelB_topSecondCheckpoint_drop_8_4]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_8_6 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 337 =
      degreeTwelveModelBTopSecondCheckpoint 8 6 := by
  rw [show 337 = 337 + 0 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_8_5,
    degreeTwelve_modelB_topSecondCheckpoint_drop_8_5]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_8_7 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 340 =
      degreeTwelveModelBTopSecondCheckpoint 8 7 := by
  rw [show 340 = 337 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_8_6,
    degreeTwelve_modelB_topSecondCheckpoint_drop_8_6]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_8_8 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 343 =
      degreeTwelveModelBTopSecondCheckpoint 8 8 := by
  rw [show 343 = 340 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_8_7,
    degreeTwelve_modelB_topSecondCheckpoint_drop_8_7]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_8_9 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 346 =
      degreeTwelveModelBTopSecondCheckpoint 8 9 := by
  rw [show 346 = 343 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_8_8,
    degreeTwelve_modelB_topSecondCheckpoint_drop_8_8]

theorem degreeTwelve_modelB_topSecondSuffix_cons_9_0 :
    degreeTwelveModelBTopSecondPairedSuffix 9 0 =
      degreeTwelveModelBTopSecondPairedBranch 9 2 ++
        degreeTwelveModelBTopSecondPairedSuffix 9 1 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_9_0 :
    (degreeTwelveModelBTopSecondCheckpoint 9 0).drop 0 =
      degreeTwelveModelBTopSecondCheckpoint 9 1 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_9_0,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_9_2,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_9_1 :
    degreeTwelveModelBTopSecondPairedSuffix 9 1 =
      degreeTwelveModelBTopSecondPairedBranch 9 3 ++
        degreeTwelveModelBTopSecondPairedSuffix 9 2 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_9_1 :
    (degreeTwelveModelBTopSecondCheckpoint 9 1).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 9 2 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_9_1,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_9_3,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_9_2 :
    degreeTwelveModelBTopSecondPairedSuffix 9 2 =
      degreeTwelveModelBTopSecondPairedBranch 9 4 ++
        degreeTwelveModelBTopSecondPairedSuffix 9 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_9_2 :
    (degreeTwelveModelBTopSecondCheckpoint 9 2).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 9 3 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_9_2,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_9_4,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_9_3 :
    degreeTwelveModelBTopSecondPairedSuffix 9 3 =
      degreeTwelveModelBTopSecondPairedBranch 9 5 ++
        degreeTwelveModelBTopSecondPairedSuffix 9 4 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_9_3 :
    (degreeTwelveModelBTopSecondCheckpoint 9 3).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 9 4 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_9_3,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_9_5,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_9_4 :
    degreeTwelveModelBTopSecondPairedSuffix 9 4 =
      degreeTwelveModelBTopSecondPairedBranch 9 6 ++
        degreeTwelveModelBTopSecondPairedSuffix 9 5 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_9_4 :
    (degreeTwelveModelBTopSecondCheckpoint 9 4).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 9 5 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_9_4,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_9_6,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_9_5 :
    degreeTwelveModelBTopSecondPairedSuffix 9 5 =
      degreeTwelveModelBTopSecondPairedBranch 9 7 ++
        degreeTwelveModelBTopSecondPairedSuffix 9 6 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_9_5 :
    (degreeTwelveModelBTopSecondCheckpoint 9 5).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 9 6 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_9_5,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_9_7,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_9_6 :
    degreeTwelveModelBTopSecondPairedSuffix 9 6 =
      degreeTwelveModelBTopSecondPairedBranch 9 8 ++
        degreeTwelveModelBTopSecondPairedSuffix 9 7 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_9_6 :
    (degreeTwelveModelBTopSecondCheckpoint 9 6).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 9 7 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_9_6,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_9_8,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_9_7 :
    degreeTwelveModelBTopSecondPairedSuffix 9 7 =
      degreeTwelveModelBTopSecondPairedBranch 9 10 ++
        degreeTwelveModelBTopSecondPairedSuffix 9 8 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_9_7 :
    (degreeTwelveModelBTopSecondCheckpoint 9 7).drop 10 =
      degreeTwelveModelBTopSecondCheckpoint 9 8 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_9_7,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_9_10,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_9_8 :
    degreeTwelveModelBTopSecondPairedSuffix 9 8 =
      degreeTwelveModelBTopSecondPairedBranch 9 11 ++
        degreeTwelveModelBTopSecondPairedSuffix 9 9 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_9_8 :
    (degreeTwelveModelBTopSecondCheckpoint 9 8).drop 0 =
      degreeTwelveModelBTopSecondCheckpoint 9 9 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_9_8,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_9_11,
    List.drop_append_length]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_9_0 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 356 =
      degreeTwelveModelBTopSecondCheckpoint 9 0 := by
  rw [show 356 = 346 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_drop_346]
  unfold degreeTwelveModelBTopSecondCheckpoint
  change _ = degreeTwelveModelBTopSecondPairedSuffix 9 0 ++
    degreeTwelveModelBPairedRootSuffix 9
  rw [degreeTwelve_modelB_pairedRootSuffix_cons_8,
    degreeTwelve_modelB_topSecond_cover 9 (by rfl) (by rfl),
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondFixed_length_9,
    List.drop_append_length]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_9_1 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 356 =
      degreeTwelveModelBTopSecondCheckpoint 9 1 := by
  rw [show 356 = 356 + 0 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_9_0,
    degreeTwelve_modelB_topSecondCheckpoint_drop_9_0]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_9_2 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 359 =
      degreeTwelveModelBTopSecondCheckpoint 9 2 := by
  rw [show 359 = 356 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_9_1,
    degreeTwelve_modelB_topSecondCheckpoint_drop_9_1]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_9_3 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 362 =
      degreeTwelveModelBTopSecondCheckpoint 9 3 := by
  rw [show 362 = 359 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_9_2,
    degreeTwelve_modelB_topSecondCheckpoint_drop_9_2]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_9_4 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 365 =
      degreeTwelveModelBTopSecondCheckpoint 9 4 := by
  rw [show 365 = 362 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_9_3,
    degreeTwelve_modelB_topSecondCheckpoint_drop_9_3]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_9_5 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 368 =
      degreeTwelveModelBTopSecondCheckpoint 9 5 := by
  rw [show 368 = 365 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_9_4,
    degreeTwelve_modelB_topSecondCheckpoint_drop_9_4]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_9_6 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 371 =
      degreeTwelveModelBTopSecondCheckpoint 9 6 := by
  rw [show 371 = 368 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_9_5,
    degreeTwelve_modelB_topSecondCheckpoint_drop_9_5]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_9_7 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 374 =
      degreeTwelveModelBTopSecondCheckpoint 9 7 := by
  rw [show 374 = 371 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_9_6,
    degreeTwelve_modelB_topSecondCheckpoint_drop_9_6]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_9_8 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 384 =
      degreeTwelveModelBTopSecondCheckpoint 9 8 := by
  rw [show 384 = 374 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_9_7,
    degreeTwelve_modelB_topSecondCheckpoint_drop_9_7]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_9_9 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 384 =
      degreeTwelveModelBTopSecondCheckpoint 9 9 := by
  rw [show 384 = 384 + 0 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_9_8,
    degreeTwelve_modelB_topSecondCheckpoint_drop_9_8]

theorem degreeTwelve_modelB_topSecondSuffix_cons_10_0 :
    degreeTwelveModelBTopSecondPairedSuffix 10 0 =
      degreeTwelveModelBTopSecondPairedBranch 10 2 ++
        degreeTwelveModelBTopSecondPairedSuffix 10 1 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_10_0 :
    (degreeTwelveModelBTopSecondCheckpoint 10 0).drop 0 =
      degreeTwelveModelBTopSecondCheckpoint 10 1 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_10_0,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_10_2,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_10_1 :
    degreeTwelveModelBTopSecondPairedSuffix 10 1 =
      degreeTwelveModelBTopSecondPairedBranch 10 3 ++
        degreeTwelveModelBTopSecondPairedSuffix 10 2 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_10_1 :
    (degreeTwelveModelBTopSecondCheckpoint 10 1).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 10 2 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_10_1,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_10_3,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_10_2 :
    degreeTwelveModelBTopSecondPairedSuffix 10 2 =
      degreeTwelveModelBTopSecondPairedBranch 10 4 ++
        degreeTwelveModelBTopSecondPairedSuffix 10 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_10_2 :
    (degreeTwelveModelBTopSecondCheckpoint 10 2).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 10 3 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_10_2,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_10_4,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_10_3 :
    degreeTwelveModelBTopSecondPairedSuffix 10 3 =
      degreeTwelveModelBTopSecondPairedBranch 10 5 ++
        degreeTwelveModelBTopSecondPairedSuffix 10 4 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_10_3 :
    (degreeTwelveModelBTopSecondCheckpoint 10 3).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 10 4 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_10_3,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_10_5,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_10_4 :
    degreeTwelveModelBTopSecondPairedSuffix 10 4 =
      degreeTwelveModelBTopSecondPairedBranch 10 6 ++
        degreeTwelveModelBTopSecondPairedSuffix 10 5 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_10_4 :
    (degreeTwelveModelBTopSecondCheckpoint 10 4).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 10 5 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_10_4,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_10_6,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_10_5 :
    degreeTwelveModelBTopSecondPairedSuffix 10 5 =
      degreeTwelveModelBTopSecondPairedBranch 10 7 ++
        degreeTwelveModelBTopSecondPairedSuffix 10 6 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_10_5 :
    (degreeTwelveModelBTopSecondCheckpoint 10 5).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 10 6 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_10_5,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_10_7,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_10_6 :
    degreeTwelveModelBTopSecondPairedSuffix 10 6 =
      degreeTwelveModelBTopSecondPairedBranch 10 8 ++
        degreeTwelveModelBTopSecondPairedSuffix 10 7 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_10_6 :
    (degreeTwelveModelBTopSecondCheckpoint 10 6).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 10 7 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_10_6,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_10_8,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_10_7 :
    degreeTwelveModelBTopSecondPairedSuffix 10 7 =
      degreeTwelveModelBTopSecondPairedBranch 10 9 ++
        degreeTwelveModelBTopSecondPairedSuffix 10 8 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_10_7 :
    (degreeTwelveModelBTopSecondCheckpoint 10 7).drop 0 =
      degreeTwelveModelBTopSecondCheckpoint 10 8 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_10_7,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_10_9,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_10_8 :
    degreeTwelveModelBTopSecondPairedSuffix 10 8 =
      degreeTwelveModelBTopSecondPairedBranch 10 11 ++
        degreeTwelveModelBTopSecondPairedSuffix 10 9 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_10_8 :
    (degreeTwelveModelBTopSecondCheckpoint 10 8).drop 10 =
      degreeTwelveModelBTopSecondCheckpoint 10 9 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_10_8,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_10_11,
    List.drop_append_length]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_10_0 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 394 =
      degreeTwelveModelBTopSecondCheckpoint 10 0 := by
  rw [show 394 = 384 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_drop_384]
  unfold degreeTwelveModelBTopSecondCheckpoint
  change _ = degreeTwelveModelBTopSecondPairedSuffix 10 0 ++
    degreeTwelveModelBPairedRootSuffix 10
  rw [degreeTwelve_modelB_pairedRootSuffix_cons_9,
    degreeTwelve_modelB_topSecond_cover 10 (by rfl) (by rfl),
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondFixed_length_10,
    List.drop_append_length]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_10_1 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 394 =
      degreeTwelveModelBTopSecondCheckpoint 10 1 := by
  rw [show 394 = 394 + 0 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_10_0,
    degreeTwelve_modelB_topSecondCheckpoint_drop_10_0]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_10_2 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 397 =
      degreeTwelveModelBTopSecondCheckpoint 10 2 := by
  rw [show 397 = 394 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_10_1,
    degreeTwelve_modelB_topSecondCheckpoint_drop_10_1]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_10_3 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 400 =
      degreeTwelveModelBTopSecondCheckpoint 10 3 := by
  rw [show 400 = 397 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_10_2,
    degreeTwelve_modelB_topSecondCheckpoint_drop_10_2]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_10_4 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 403 =
      degreeTwelveModelBTopSecondCheckpoint 10 4 := by
  rw [show 403 = 400 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_10_3,
    degreeTwelve_modelB_topSecondCheckpoint_drop_10_3]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_10_5 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 406 =
      degreeTwelveModelBTopSecondCheckpoint 10 5 := by
  rw [show 406 = 403 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_10_4,
    degreeTwelve_modelB_topSecondCheckpoint_drop_10_4]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_10_6 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 409 =
      degreeTwelveModelBTopSecondCheckpoint 10 6 := by
  rw [show 409 = 406 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_10_5,
    degreeTwelve_modelB_topSecondCheckpoint_drop_10_5]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_10_7 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 412 =
      degreeTwelveModelBTopSecondCheckpoint 10 7 := by
  rw [show 412 = 409 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_10_6,
    degreeTwelve_modelB_topSecondCheckpoint_drop_10_6]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_10_8 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 412 =
      degreeTwelveModelBTopSecondCheckpoint 10 8 := by
  rw [show 412 = 412 + 0 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_10_7,
    degreeTwelve_modelB_topSecondCheckpoint_drop_10_7]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_10_9 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 422 =
      degreeTwelveModelBTopSecondCheckpoint 10 9 := by
  rw [show 422 = 412 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_10_8,
    degreeTwelve_modelB_topSecondCheckpoint_drop_10_8]

theorem degreeTwelve_modelB_topSecondSuffix_cons_11_0 :
    degreeTwelveModelBTopSecondPairedSuffix 11 0 =
      degreeTwelveModelBTopSecondPairedBranch 11 2 ++
        degreeTwelveModelBTopSecondPairedSuffix 11 1 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_11_0 :
    (degreeTwelveModelBTopSecondCheckpoint 11 0).drop 0 =
      degreeTwelveModelBTopSecondCheckpoint 11 1 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_11_0,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_11_2,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_11_1 :
    degreeTwelveModelBTopSecondPairedSuffix 11 1 =
      degreeTwelveModelBTopSecondPairedBranch 11 3 ++
        degreeTwelveModelBTopSecondPairedSuffix 11 2 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_11_1 :
    (degreeTwelveModelBTopSecondCheckpoint 11 1).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 11 2 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_11_1,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_11_3,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_11_2 :
    degreeTwelveModelBTopSecondPairedSuffix 11 2 =
      degreeTwelveModelBTopSecondPairedBranch 11 4 ++
        degreeTwelveModelBTopSecondPairedSuffix 11 3 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_11_2 :
    (degreeTwelveModelBTopSecondCheckpoint 11 2).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 11 3 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_11_2,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_11_4,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_11_3 :
    degreeTwelveModelBTopSecondPairedSuffix 11 3 =
      degreeTwelveModelBTopSecondPairedBranch 11 5 ++
        degreeTwelveModelBTopSecondPairedSuffix 11 4 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_11_3 :
    (degreeTwelveModelBTopSecondCheckpoint 11 3).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 11 4 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_11_3,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_11_5,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_11_4 :
    degreeTwelveModelBTopSecondPairedSuffix 11 4 =
      degreeTwelveModelBTopSecondPairedBranch 11 6 ++
        degreeTwelveModelBTopSecondPairedSuffix 11 5 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_11_4 :
    (degreeTwelveModelBTopSecondCheckpoint 11 4).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 11 5 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_11_4,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_11_6,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_11_5 :
    degreeTwelveModelBTopSecondPairedSuffix 11 5 =
      degreeTwelveModelBTopSecondPairedBranch 11 7 ++
        degreeTwelveModelBTopSecondPairedSuffix 11 6 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_11_5 :
    (degreeTwelveModelBTopSecondCheckpoint 11 5).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 11 6 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_11_5,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_11_7,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_11_6 :
    degreeTwelveModelBTopSecondPairedSuffix 11 6 =
      degreeTwelveModelBTopSecondPairedBranch 11 8 ++
        degreeTwelveModelBTopSecondPairedSuffix 11 7 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_11_6 :
    (degreeTwelveModelBTopSecondCheckpoint 11 6).drop 3 =
      degreeTwelveModelBTopSecondCheckpoint 11 7 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_11_6,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_11_8,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_11_7 :
    degreeTwelveModelBTopSecondPairedSuffix 11 7 =
      degreeTwelveModelBTopSecondPairedBranch 11 9 ++
        degreeTwelveModelBTopSecondPairedSuffix 11 8 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_11_7 :
    (degreeTwelveModelBTopSecondCheckpoint 11 7).drop 10 =
      degreeTwelveModelBTopSecondCheckpoint 11 8 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_11_7,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_11_9,
    List.drop_append_length]

theorem degreeTwelve_modelB_topSecondSuffix_cons_11_8 :
    degreeTwelveModelBTopSecondPairedSuffix 11 8 =
      degreeTwelveModelBTopSecondPairedBranch 11 10 ++
        degreeTwelveModelBTopSecondPairedSuffix 11 9 := by
  rfl

theorem degreeTwelve_modelB_topSecondCheckpoint_drop_11_8 :
    (degreeTwelveModelBTopSecondCheckpoint 11 8).drop 0 =
      degreeTwelveModelBTopSecondCheckpoint 11 9 := by
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_11_8,
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondPaired_length_11_10,
    List.drop_append_length]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_11_0 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 432 =
      degreeTwelveModelBTopSecondCheckpoint 11 0 := by
  rw [show 432 = 422 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_drop_422]
  unfold degreeTwelveModelBTopSecondCheckpoint
  change _ = degreeTwelveModelBTopSecondPairedSuffix 11 0 ++
    degreeTwelveModelBPairedRootSuffix 11
  rw [degreeTwelve_modelB_pairedRootSuffix_cons_10,
    degreeTwelve_modelB_topSecond_cover 11 (by rfl) (by rfl),
    List.append_assoc,
    ← degreeTwelve_modelB_topSecondFixed_length_11,
    List.drop_append_length]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_11_1 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 432 =
      degreeTwelveModelBTopSecondCheckpoint 11 1 := by
  rw [show 432 = 432 + 0 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_11_0,
    degreeTwelve_modelB_topSecondCheckpoint_drop_11_0]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_11_2 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 435 =
      degreeTwelveModelBTopSecondCheckpoint 11 2 := by
  rw [show 435 = 432 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_11_1,
    degreeTwelve_modelB_topSecondCheckpoint_drop_11_1]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_11_3 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 438 =
      degreeTwelveModelBTopSecondCheckpoint 11 3 := by
  rw [show 438 = 435 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_11_2,
    degreeTwelve_modelB_topSecondCheckpoint_drop_11_2]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_11_4 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 441 =
      degreeTwelveModelBTopSecondCheckpoint 11 4 := by
  rw [show 441 = 438 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_11_3,
    degreeTwelve_modelB_topSecondCheckpoint_drop_11_3]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_11_5 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 444 =
      degreeTwelveModelBTopSecondCheckpoint 11 5 := by
  rw [show 444 = 441 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_11_4,
    degreeTwelve_modelB_topSecondCheckpoint_drop_11_4]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_11_6 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 447 =
      degreeTwelveModelBTopSecondCheckpoint 11 6 := by
  rw [show 447 = 444 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_11_5,
    degreeTwelve_modelB_topSecondCheckpoint_drop_11_5]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_11_7 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 450 =
      degreeTwelveModelBTopSecondCheckpoint 11 7 := by
  rw [show 450 = 447 + 3 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_11_6,
    degreeTwelve_modelB_topSecondCheckpoint_drop_11_6]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_11_8 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 460 =
      degreeTwelveModelBTopSecondCheckpoint 11 8 := by
  rw [show 460 = 450 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_11_7,
    degreeTwelve_modelB_topSecondCheckpoint_drop_11_7]

theorem degreeTwelve_modelB_frontier_topSecondCheckpoint_11_9 :
    (compatibleInvolutionFrontierStates 12 model12B.x).drop 460 =
      degreeTwelveModelBTopSecondCheckpoint 11 9 := by
  rw [show 460 = 460 + 0 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_11_8,
    degreeTwelve_modelB_topSecondCheckpoint_drop_11_8]


/-! Component data keeps final block normalization below the recursion limit. -/

theorem degreeTwelve_modelB_topSecondFixed_data_3 :
    degreeTwelveModelBTopSecondFixedBranch 3 = [
      degreeTwelveModelBFrontierState118,
      degreeTwelveModelBFrontierState119,
      degreeTwelveModelBFrontierState120,
      degreeTwelveModelBFrontierState121,
      degreeTwelveModelBFrontierState122,
      degreeTwelveModelBFrontierState123,
      degreeTwelveModelBFrontierState124,
      degreeTwelveModelBFrontierState125,
      degreeTwelveModelBFrontierState126,
      degreeTwelveModelBFrontierState127
    ] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_3_2 :
    degreeTwelveModelBTopSecondPairedBranch 3 2 = [] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_3_4 :
    degreeTwelveModelBTopSecondPairedBranch 3 4 = [
      degreeTwelveModelBFrontierState128,
      degreeTwelveModelBFrontierState129,
      degreeTwelveModelBFrontierState130,
      degreeTwelveModelBFrontierState131,
      degreeTwelveModelBFrontierState132,
      degreeTwelveModelBFrontierState133,
      degreeTwelveModelBFrontierState134,
      degreeTwelveModelBFrontierState135,
      degreeTwelveModelBFrontierState136,
      degreeTwelveModelBFrontierState137
    ] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_3_5 :
    degreeTwelveModelBTopSecondPairedBranch 3 5 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_3_6_9 :
    degreeTwelveModelBTopThirdPairedBranch 3 6 9 =
      [degreeTwelveModelBFrontierState138] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_3_6_10 :
    degreeTwelveModelBTopThirdPairedBranch 3 6 10 =
      [degreeTwelveModelBFrontierState139] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_3_6_11 :
    degreeTwelveModelBTopThirdPairedBranch 3 6 11 =
      [degreeTwelveModelBFrontierState140] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_3_6 :
    degreeTwelveModelBTopSecondPairedBranch 3 6 = [
      degreeTwelveModelBFrontierState138,
      degreeTwelveModelBFrontierState139,
      degreeTwelveModelBFrontierState140
    ] := by
  have h_4 : degreeTwelveModelBTopThirdPairedBranch 3 6 4 = [] := by
    rfl
  have h_5 : degreeTwelveModelBTopThirdPairedBranch 3 6 5 = [] := by
    rfl
  have h_7 : degreeTwelveModelBTopThirdPairedBranch 3 6 7 = [] := by
    rfl
  have h_8 : degreeTwelveModelBTopThirdPairedBranch 3 6 8 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 3 6 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_3_6,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 3 6 4 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 6 5 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 6 7 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 6 8 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 6 9 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 6 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 6 11 6 (by rfl),
    h_4,
    h_5,
    h_7,
    h_8,
    degreeTwelve_modelB_topThirdPaired_data_3_6_9,
    degreeTwelve_modelB_topThirdPaired_data_3_6_10,
    degreeTwelve_modelB_topThirdPaired_data_3_6_11,
    degreeTwelve_modelB_topThirdSuffix_empty 3 6 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_3_7_9 :
    degreeTwelveModelBTopThirdPairedBranch 3 7 9 =
      [degreeTwelveModelBFrontierState141] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_3_7_10 :
    degreeTwelveModelBTopThirdPairedBranch 3 7 10 =
      [degreeTwelveModelBFrontierState142] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_3_7_11 :
    degreeTwelveModelBTopThirdPairedBranch 3 7 11 =
      [degreeTwelveModelBFrontierState143] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_3_7 :
    degreeTwelveModelBTopSecondPairedBranch 3 7 = [
      degreeTwelveModelBFrontierState141,
      degreeTwelveModelBFrontierState142,
      degreeTwelveModelBFrontierState143
    ] := by
  have h_4 : degreeTwelveModelBTopThirdPairedBranch 3 7 4 = [] := by
    rfl
  have h_5 : degreeTwelveModelBTopThirdPairedBranch 3 7 5 = [] := by
    rfl
  have h_6 : degreeTwelveModelBTopThirdPairedBranch 3 7 6 = [] := by
    rfl
  have h_8 : degreeTwelveModelBTopThirdPairedBranch 3 7 8 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 3 7 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_3_7,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 3 7 4 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 7 5 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 7 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 7 8 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 7 9 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 7 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 7 11 6 (by rfl),
    h_4,
    h_5,
    h_6,
    h_8,
    degreeTwelve_modelB_topThirdPaired_data_3_7_9,
    degreeTwelve_modelB_topThirdPaired_data_3_7_10,
    degreeTwelve_modelB_topThirdPaired_data_3_7_11,
    degreeTwelve_modelB_topThirdSuffix_empty 3 7 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_3_8_9 :
    degreeTwelveModelBTopThirdPairedBranch 3 8 9 =
      [degreeTwelveModelBFrontierState144] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_3_8_10 :
    degreeTwelveModelBTopThirdPairedBranch 3 8 10 =
      [degreeTwelveModelBFrontierState145] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_3_8_11 :
    degreeTwelveModelBTopThirdPairedBranch 3 8 11 =
      [degreeTwelveModelBFrontierState146] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_3_8 :
    degreeTwelveModelBTopSecondPairedBranch 3 8 = [
      degreeTwelveModelBFrontierState144,
      degreeTwelveModelBFrontierState145,
      degreeTwelveModelBFrontierState146
    ] := by
  have h_4 : degreeTwelveModelBTopThirdPairedBranch 3 8 4 = [] := by
    rfl
  have h_5 : degreeTwelveModelBTopThirdPairedBranch 3 8 5 = [] := by
    rfl
  have h_6 : degreeTwelveModelBTopThirdPairedBranch 3 8 6 = [] := by
    rfl
  have h_7 : degreeTwelveModelBTopThirdPairedBranch 3 8 7 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 3 8 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_3_8,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 3 8 4 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 8 5 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 8 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 8 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 8 9 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 8 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 8 11 6 (by rfl),
    h_4,
    h_5,
    h_6,
    h_7,
    degreeTwelve_modelB_topThirdPaired_data_3_8_9,
    degreeTwelve_modelB_topThirdPaired_data_3_8_10,
    degreeTwelve_modelB_topThirdPaired_data_3_8_11,
    degreeTwelve_modelB_topThirdSuffix_empty 3 8 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_data_3_9 :
    degreeTwelveModelBTopThirdFixedBranch 3 9 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_3_9_6 :
    degreeTwelveModelBTopThirdPairedBranch 3 9 6 =
      [degreeTwelveModelBFrontierState147] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_3_9_7 :
    degreeTwelveModelBTopThirdPairedBranch 3 9 7 =
      [degreeTwelveModelBFrontierState148] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_3_9_8 :
    degreeTwelveModelBTopThirdPairedBranch 3 9 8 =
      [degreeTwelveModelBFrontierState149] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_3_9 :
    degreeTwelveModelBTopSecondPairedBranch 3 9 = [
      degreeTwelveModelBFrontierState147,
      degreeTwelveModelBFrontierState148,
      degreeTwelveModelBFrontierState149
    ] := by
  have h_4 : degreeTwelveModelBTopThirdPairedBranch 3 9 4 = [] := by
    rfl
  have h_5 : degreeTwelveModelBTopThirdPairedBranch 3 9 5 = [] := by
    rfl
  have h_10 : degreeTwelveModelBTopThirdPairedBranch 3 9 10 = [] := by
    rfl
  have h_11 : degreeTwelveModelBTopThirdPairedBranch 3 9 11 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 3 9 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_data_3_9,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 3 9 4 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 9 5 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 9 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 9 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 9 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 9 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 9 11 6 (by rfl),
    h_4,
    h_5,
    degreeTwelve_modelB_topThirdPaired_data_3_9_6,
    degreeTwelve_modelB_topThirdPaired_data_3_9_7,
    degreeTwelve_modelB_topThirdPaired_data_3_9_8,
    h_10,
    h_11,
    degreeTwelve_modelB_topThirdSuffix_empty 3 9 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_3_10_6 :
    degreeTwelveModelBTopThirdPairedBranch 3 10 6 =
      [degreeTwelveModelBFrontierState150] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_3_10_7 :
    degreeTwelveModelBTopThirdPairedBranch 3 10 7 =
      [degreeTwelveModelBFrontierState151] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_3_10_8 :
    degreeTwelveModelBTopThirdPairedBranch 3 10 8 =
      [degreeTwelveModelBFrontierState152] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_3_10 :
    degreeTwelveModelBTopSecondPairedBranch 3 10 = [
      degreeTwelveModelBFrontierState150,
      degreeTwelveModelBFrontierState151,
      degreeTwelveModelBFrontierState152
    ] := by
  have h_4 : degreeTwelveModelBTopThirdPairedBranch 3 10 4 = [] := by
    rfl
  have h_5 : degreeTwelveModelBTopThirdPairedBranch 3 10 5 = [] := by
    rfl
  have h_9 : degreeTwelveModelBTopThirdPairedBranch 3 10 9 = [] := by
    rfl
  have h_11 : degreeTwelveModelBTopThirdPairedBranch 3 10 11 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 3 10 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_3_10,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 3 10 4 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 10 5 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 10 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 10 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 10 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 10 9 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 10 11 6 (by rfl),
    h_4,
    h_5,
    degreeTwelve_modelB_topThirdPaired_data_3_10_6,
    degreeTwelve_modelB_topThirdPaired_data_3_10_7,
    degreeTwelve_modelB_topThirdPaired_data_3_10_8,
    h_9,
    h_11,
    degreeTwelve_modelB_topThirdSuffix_empty 3 10 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_3_11_6 :
    degreeTwelveModelBTopThirdPairedBranch 3 11 6 =
      [degreeTwelveModelBFrontierState153] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_3_11_7 :
    degreeTwelveModelBTopThirdPairedBranch 3 11 7 =
      [degreeTwelveModelBFrontierState154] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_3_11_8 :
    degreeTwelveModelBTopThirdPairedBranch 3 11 8 =
      [degreeTwelveModelBFrontierState155] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_3_11 :
    degreeTwelveModelBTopSecondPairedBranch 3 11 = [
      degreeTwelveModelBFrontierState153,
      degreeTwelveModelBFrontierState154,
      degreeTwelveModelBFrontierState155
    ] := by
  have h_4 : degreeTwelveModelBTopThirdPairedBranch 3 11 4 = [] := by
    rfl
  have h_5 : degreeTwelveModelBTopThirdPairedBranch 3 11 5 = [] := by
    rfl
  have h_9 : degreeTwelveModelBTopThirdPairedBranch 3 11 9 = [] := by
    rfl
  have h_10 : degreeTwelveModelBTopThirdPairedBranch 3 11 10 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 3 11 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_3_11,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 3 11 4 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 11 5 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 11 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 11 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 11 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 11 9 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 3 11 10 6 (by rfl),
    h_4,
    h_5,
    degreeTwelve_modelB_topThirdPaired_data_3_11_6,
    degreeTwelve_modelB_topThirdPaired_data_3_11_7,
    degreeTwelve_modelB_topThirdPaired_data_3_11_8,
    h_9,
    h_10,
    degreeTwelve_modelB_topThirdSuffix_empty 3 11 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topSecondFixed_data_4 :
    degreeTwelveModelBTopSecondFixedBranch 4 = [
      degreeTwelveModelBFrontierState156,
      degreeTwelveModelBFrontierState157,
      degreeTwelveModelBFrontierState158,
      degreeTwelveModelBFrontierState159,
      degreeTwelveModelBFrontierState160,
      degreeTwelveModelBFrontierState161,
      degreeTwelveModelBFrontierState162,
      degreeTwelveModelBFrontierState163,
      degreeTwelveModelBFrontierState164,
      degreeTwelveModelBFrontierState165
    ] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_4_2 :
    degreeTwelveModelBTopSecondPairedBranch 4 2 = [] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_4_3 :
    degreeTwelveModelBTopSecondPairedBranch 4 3 = [] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_4_5 :
    degreeTwelveModelBTopSecondPairedBranch 4 5 = [
      degreeTwelveModelBFrontierState166,
      degreeTwelveModelBFrontierState167,
      degreeTwelveModelBFrontierState168,
      degreeTwelveModelBFrontierState169,
      degreeTwelveModelBFrontierState170,
      degreeTwelveModelBFrontierState171,
      degreeTwelveModelBFrontierState172,
      degreeTwelveModelBFrontierState173,
      degreeTwelveModelBFrontierState174,
      degreeTwelveModelBFrontierState175
    ] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_4_6_9 :
    degreeTwelveModelBTopThirdPairedBranch 4 6 9 =
      [degreeTwelveModelBFrontierState176] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_4_6_10 :
    degreeTwelveModelBTopThirdPairedBranch 4 6 10 =
      [degreeTwelveModelBFrontierState177] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_4_6_11 :
    degreeTwelveModelBTopThirdPairedBranch 4 6 11 =
      [degreeTwelveModelBFrontierState178] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_4_6 :
    degreeTwelveModelBTopSecondPairedBranch 4 6 = [
      degreeTwelveModelBFrontierState176,
      degreeTwelveModelBFrontierState177,
      degreeTwelveModelBFrontierState178
    ] := by
  have h_3 : degreeTwelveModelBTopThirdPairedBranch 4 6 3 = [] := by
    rfl
  have h_5 : degreeTwelveModelBTopThirdPairedBranch 4 6 5 = [] := by
    rfl
  have h_7 : degreeTwelveModelBTopThirdPairedBranch 4 6 7 = [] := by
    rfl
  have h_8 : degreeTwelveModelBTopThirdPairedBranch 4 6 8 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 4 6 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_4_6,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 4 6 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 6 5 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 6 7 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 6 8 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 6 9 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 6 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 6 11 6 (by rfl),
    h_3,
    h_5,
    h_7,
    h_8,
    degreeTwelve_modelB_topThirdPaired_data_4_6_9,
    degreeTwelve_modelB_topThirdPaired_data_4_6_10,
    degreeTwelve_modelB_topThirdPaired_data_4_6_11,
    degreeTwelve_modelB_topThirdSuffix_empty 4 6 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_4_7_9 :
    degreeTwelveModelBTopThirdPairedBranch 4 7 9 =
      [degreeTwelveModelBFrontierState179] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_4_7_10 :
    degreeTwelveModelBTopThirdPairedBranch 4 7 10 =
      [degreeTwelveModelBFrontierState180] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_4_7_11 :
    degreeTwelveModelBTopThirdPairedBranch 4 7 11 =
      [degreeTwelveModelBFrontierState181] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_4_7 :
    degreeTwelveModelBTopSecondPairedBranch 4 7 = [
      degreeTwelveModelBFrontierState179,
      degreeTwelveModelBFrontierState180,
      degreeTwelveModelBFrontierState181
    ] := by
  have h_3 : degreeTwelveModelBTopThirdPairedBranch 4 7 3 = [] := by
    rfl
  have h_5 : degreeTwelveModelBTopThirdPairedBranch 4 7 5 = [] := by
    rfl
  have h_6 : degreeTwelveModelBTopThirdPairedBranch 4 7 6 = [] := by
    rfl
  have h_8 : degreeTwelveModelBTopThirdPairedBranch 4 7 8 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 4 7 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_4_7,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 4 7 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 7 5 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 7 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 7 8 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 7 9 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 7 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 7 11 6 (by rfl),
    h_3,
    h_5,
    h_6,
    h_8,
    degreeTwelve_modelB_topThirdPaired_data_4_7_9,
    degreeTwelve_modelB_topThirdPaired_data_4_7_10,
    degreeTwelve_modelB_topThirdPaired_data_4_7_11,
    degreeTwelve_modelB_topThirdSuffix_empty 4 7 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_4_8_9 :
    degreeTwelveModelBTopThirdPairedBranch 4 8 9 =
      [degreeTwelveModelBFrontierState182] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_4_8_10 :
    degreeTwelveModelBTopThirdPairedBranch 4 8 10 =
      [degreeTwelveModelBFrontierState183] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_4_8_11 :
    degreeTwelveModelBTopThirdPairedBranch 4 8 11 =
      [degreeTwelveModelBFrontierState184] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_4_8 :
    degreeTwelveModelBTopSecondPairedBranch 4 8 = [
      degreeTwelveModelBFrontierState182,
      degreeTwelveModelBFrontierState183,
      degreeTwelveModelBFrontierState184
    ] := by
  have h_3 : degreeTwelveModelBTopThirdPairedBranch 4 8 3 = [] := by
    rfl
  have h_5 : degreeTwelveModelBTopThirdPairedBranch 4 8 5 = [] := by
    rfl
  have h_6 : degreeTwelveModelBTopThirdPairedBranch 4 8 6 = [] := by
    rfl
  have h_7 : degreeTwelveModelBTopThirdPairedBranch 4 8 7 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 4 8 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_4_8,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 4 8 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 8 5 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 8 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 8 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 8 9 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 8 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 8 11 6 (by rfl),
    h_3,
    h_5,
    h_6,
    h_7,
    degreeTwelve_modelB_topThirdPaired_data_4_8_9,
    degreeTwelve_modelB_topThirdPaired_data_4_8_10,
    degreeTwelve_modelB_topThirdPaired_data_4_8_11,
    degreeTwelve_modelB_topThirdSuffix_empty 4 8 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_data_4_9 :
    degreeTwelveModelBTopThirdFixedBranch 4 9 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_4_9_6 :
    degreeTwelveModelBTopThirdPairedBranch 4 9 6 =
      [degreeTwelveModelBFrontierState185] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_4_9_7 :
    degreeTwelveModelBTopThirdPairedBranch 4 9 7 =
      [degreeTwelveModelBFrontierState186] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_4_9_8 :
    degreeTwelveModelBTopThirdPairedBranch 4 9 8 =
      [degreeTwelveModelBFrontierState187] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_4_9 :
    degreeTwelveModelBTopSecondPairedBranch 4 9 = [
      degreeTwelveModelBFrontierState185,
      degreeTwelveModelBFrontierState186,
      degreeTwelveModelBFrontierState187
    ] := by
  have h_3 : degreeTwelveModelBTopThirdPairedBranch 4 9 3 = [] := by
    rfl
  have h_5 : degreeTwelveModelBTopThirdPairedBranch 4 9 5 = [] := by
    rfl
  have h_10 : degreeTwelveModelBTopThirdPairedBranch 4 9 10 = [] := by
    rfl
  have h_11 : degreeTwelveModelBTopThirdPairedBranch 4 9 11 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 4 9 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_data_4_9,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 4 9 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 9 5 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 9 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 9 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 9 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 9 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 9 11 6 (by rfl),
    h_3,
    h_5,
    degreeTwelve_modelB_topThirdPaired_data_4_9_6,
    degreeTwelve_modelB_topThirdPaired_data_4_9_7,
    degreeTwelve_modelB_topThirdPaired_data_4_9_8,
    h_10,
    h_11,
    degreeTwelve_modelB_topThirdSuffix_empty 4 9 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_4_10_6 :
    degreeTwelveModelBTopThirdPairedBranch 4 10 6 =
      [degreeTwelveModelBFrontierState188] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_4_10_7 :
    degreeTwelveModelBTopThirdPairedBranch 4 10 7 =
      [degreeTwelveModelBFrontierState189] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_4_10_8 :
    degreeTwelveModelBTopThirdPairedBranch 4 10 8 =
      [degreeTwelveModelBFrontierState190] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_4_10 :
    degreeTwelveModelBTopSecondPairedBranch 4 10 = [
      degreeTwelveModelBFrontierState188,
      degreeTwelveModelBFrontierState189,
      degreeTwelveModelBFrontierState190
    ] := by
  have h_3 : degreeTwelveModelBTopThirdPairedBranch 4 10 3 = [] := by
    rfl
  have h_5 : degreeTwelveModelBTopThirdPairedBranch 4 10 5 = [] := by
    rfl
  have h_9 : degreeTwelveModelBTopThirdPairedBranch 4 10 9 = [] := by
    rfl
  have h_11 : degreeTwelveModelBTopThirdPairedBranch 4 10 11 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 4 10 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_4_10,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 4 10 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 10 5 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 10 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 10 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 10 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 10 9 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 10 11 6 (by rfl),
    h_3,
    h_5,
    degreeTwelve_modelB_topThirdPaired_data_4_10_6,
    degreeTwelve_modelB_topThirdPaired_data_4_10_7,
    degreeTwelve_modelB_topThirdPaired_data_4_10_8,
    h_9,
    h_11,
    degreeTwelve_modelB_topThirdSuffix_empty 4 10 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_4_11_6 :
    degreeTwelveModelBTopThirdPairedBranch 4 11 6 =
      [degreeTwelveModelBFrontierState191] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_4_11_7 :
    degreeTwelveModelBTopThirdPairedBranch 4 11 7 =
      [degreeTwelveModelBFrontierState192] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_4_11_8 :
    degreeTwelveModelBTopThirdPairedBranch 4 11 8 =
      [degreeTwelveModelBFrontierState193] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_4_11 :
    degreeTwelveModelBTopSecondPairedBranch 4 11 = [
      degreeTwelveModelBFrontierState191,
      degreeTwelveModelBFrontierState192,
      degreeTwelveModelBFrontierState193
    ] := by
  have h_3 : degreeTwelveModelBTopThirdPairedBranch 4 11 3 = [] := by
    rfl
  have h_5 : degreeTwelveModelBTopThirdPairedBranch 4 11 5 = [] := by
    rfl
  have h_9 : degreeTwelveModelBTopThirdPairedBranch 4 11 9 = [] := by
    rfl
  have h_10 : degreeTwelveModelBTopThirdPairedBranch 4 11 10 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 4 11 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_4_11,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 4 11 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 11 5 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 11 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 11 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 11 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 11 9 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 4 11 10 6 (by rfl),
    h_3,
    h_5,
    degreeTwelve_modelB_topThirdPaired_data_4_11_6,
    degreeTwelve_modelB_topThirdPaired_data_4_11_7,
    degreeTwelve_modelB_topThirdPaired_data_4_11_8,
    h_9,
    h_10,
    degreeTwelve_modelB_topThirdSuffix_empty 4 11 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topSecondFixed_data_5 :
    degreeTwelveModelBTopSecondFixedBranch 5 = [
      degreeTwelveModelBFrontierState194,
      degreeTwelveModelBFrontierState195,
      degreeTwelveModelBFrontierState196,
      degreeTwelveModelBFrontierState197,
      degreeTwelveModelBFrontierState198,
      degreeTwelveModelBFrontierState199,
      degreeTwelveModelBFrontierState200,
      degreeTwelveModelBFrontierState201,
      degreeTwelveModelBFrontierState202,
      degreeTwelveModelBFrontierState203
    ] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_5_2 :
    degreeTwelveModelBTopSecondPairedBranch 5 2 = [] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_5_3 :
    degreeTwelveModelBTopSecondPairedBranch 5 3 = [
      degreeTwelveModelBFrontierState204,
      degreeTwelveModelBFrontierState205,
      degreeTwelveModelBFrontierState206,
      degreeTwelveModelBFrontierState207,
      degreeTwelveModelBFrontierState208,
      degreeTwelveModelBFrontierState209,
      degreeTwelveModelBFrontierState210,
      degreeTwelveModelBFrontierState211,
      degreeTwelveModelBFrontierState212,
      degreeTwelveModelBFrontierState213
    ] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_5_4 :
    degreeTwelveModelBTopSecondPairedBranch 5 4 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_5_6_9 :
    degreeTwelveModelBTopThirdPairedBranch 5 6 9 =
      [degreeTwelveModelBFrontierState214] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_5_6_10 :
    degreeTwelveModelBTopThirdPairedBranch 5 6 10 =
      [degreeTwelveModelBFrontierState215] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_5_6_11 :
    degreeTwelveModelBTopThirdPairedBranch 5 6 11 =
      [degreeTwelveModelBFrontierState216] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_5_6 :
    degreeTwelveModelBTopSecondPairedBranch 5 6 = [
      degreeTwelveModelBFrontierState214,
      degreeTwelveModelBFrontierState215,
      degreeTwelveModelBFrontierState216
    ] := by
  have h_3 : degreeTwelveModelBTopThirdPairedBranch 5 6 3 = [] := by
    rfl
  have h_4 : degreeTwelveModelBTopThirdPairedBranch 5 6 4 = [] := by
    rfl
  have h_7 : degreeTwelveModelBTopThirdPairedBranch 5 6 7 = [] := by
    rfl
  have h_8 : degreeTwelveModelBTopThirdPairedBranch 5 6 8 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 5 6 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_5_6,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 5 6 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 6 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 6 7 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 6 8 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 6 9 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 6 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 6 11 6 (by rfl),
    h_3,
    h_4,
    h_7,
    h_8,
    degreeTwelve_modelB_topThirdPaired_data_5_6_9,
    degreeTwelve_modelB_topThirdPaired_data_5_6_10,
    degreeTwelve_modelB_topThirdPaired_data_5_6_11,
    degreeTwelve_modelB_topThirdSuffix_empty 5 6 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_5_7_9 :
    degreeTwelveModelBTopThirdPairedBranch 5 7 9 =
      [degreeTwelveModelBFrontierState217] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_5_7_10 :
    degreeTwelveModelBTopThirdPairedBranch 5 7 10 =
      [degreeTwelveModelBFrontierState218] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_5_7_11 :
    degreeTwelveModelBTopThirdPairedBranch 5 7 11 =
      [degreeTwelveModelBFrontierState219] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_5_7 :
    degreeTwelveModelBTopSecondPairedBranch 5 7 = [
      degreeTwelveModelBFrontierState217,
      degreeTwelveModelBFrontierState218,
      degreeTwelveModelBFrontierState219
    ] := by
  have h_3 : degreeTwelveModelBTopThirdPairedBranch 5 7 3 = [] := by
    rfl
  have h_4 : degreeTwelveModelBTopThirdPairedBranch 5 7 4 = [] := by
    rfl
  have h_6 : degreeTwelveModelBTopThirdPairedBranch 5 7 6 = [] := by
    rfl
  have h_8 : degreeTwelveModelBTopThirdPairedBranch 5 7 8 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 5 7 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_5_7,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 5 7 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 7 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 7 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 7 8 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 7 9 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 7 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 7 11 6 (by rfl),
    h_3,
    h_4,
    h_6,
    h_8,
    degreeTwelve_modelB_topThirdPaired_data_5_7_9,
    degreeTwelve_modelB_topThirdPaired_data_5_7_10,
    degreeTwelve_modelB_topThirdPaired_data_5_7_11,
    degreeTwelve_modelB_topThirdSuffix_empty 5 7 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_5_8_9 :
    degreeTwelveModelBTopThirdPairedBranch 5 8 9 =
      [degreeTwelveModelBFrontierState220] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_5_8_10 :
    degreeTwelveModelBTopThirdPairedBranch 5 8 10 =
      [degreeTwelveModelBFrontierState221] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_5_8_11 :
    degreeTwelveModelBTopThirdPairedBranch 5 8 11 =
      [degreeTwelveModelBFrontierState222] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_5_8 :
    degreeTwelveModelBTopSecondPairedBranch 5 8 = [
      degreeTwelveModelBFrontierState220,
      degreeTwelveModelBFrontierState221,
      degreeTwelveModelBFrontierState222
    ] := by
  have h_3 : degreeTwelveModelBTopThirdPairedBranch 5 8 3 = [] := by
    rfl
  have h_4 : degreeTwelveModelBTopThirdPairedBranch 5 8 4 = [] := by
    rfl
  have h_6 : degreeTwelveModelBTopThirdPairedBranch 5 8 6 = [] := by
    rfl
  have h_7 : degreeTwelveModelBTopThirdPairedBranch 5 8 7 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 5 8 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_5_8,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 5 8 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 8 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 8 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 8 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 8 9 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 8 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 8 11 6 (by rfl),
    h_3,
    h_4,
    h_6,
    h_7,
    degreeTwelve_modelB_topThirdPaired_data_5_8_9,
    degreeTwelve_modelB_topThirdPaired_data_5_8_10,
    degreeTwelve_modelB_topThirdPaired_data_5_8_11,
    degreeTwelve_modelB_topThirdSuffix_empty 5 8 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_data_5_9 :
    degreeTwelveModelBTopThirdFixedBranch 5 9 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_5_9_6 :
    degreeTwelveModelBTopThirdPairedBranch 5 9 6 =
      [degreeTwelveModelBFrontierState223] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_5_9_7 :
    degreeTwelveModelBTopThirdPairedBranch 5 9 7 =
      [degreeTwelveModelBFrontierState224] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_5_9_8 :
    degreeTwelveModelBTopThirdPairedBranch 5 9 8 =
      [degreeTwelveModelBFrontierState225] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_5_9 :
    degreeTwelveModelBTopSecondPairedBranch 5 9 = [
      degreeTwelveModelBFrontierState223,
      degreeTwelveModelBFrontierState224,
      degreeTwelveModelBFrontierState225
    ] := by
  have h_3 : degreeTwelveModelBTopThirdPairedBranch 5 9 3 = [] := by
    rfl
  have h_4 : degreeTwelveModelBTopThirdPairedBranch 5 9 4 = [] := by
    rfl
  have h_10 : degreeTwelveModelBTopThirdPairedBranch 5 9 10 = [] := by
    rfl
  have h_11 : degreeTwelveModelBTopThirdPairedBranch 5 9 11 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 5 9 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_data_5_9,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 5 9 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 9 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 9 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 9 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 9 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 9 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 9 11 6 (by rfl),
    h_3,
    h_4,
    degreeTwelve_modelB_topThirdPaired_data_5_9_6,
    degreeTwelve_modelB_topThirdPaired_data_5_9_7,
    degreeTwelve_modelB_topThirdPaired_data_5_9_8,
    h_10,
    h_11,
    degreeTwelve_modelB_topThirdSuffix_empty 5 9 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_5_10_6 :
    degreeTwelveModelBTopThirdPairedBranch 5 10 6 =
      [degreeTwelveModelBFrontierState226] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_5_10_7 :
    degreeTwelveModelBTopThirdPairedBranch 5 10 7 =
      [degreeTwelveModelBFrontierState227] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_5_10_8 :
    degreeTwelveModelBTopThirdPairedBranch 5 10 8 =
      [degreeTwelveModelBFrontierState228] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_5_10 :
    degreeTwelveModelBTopSecondPairedBranch 5 10 = [
      degreeTwelveModelBFrontierState226,
      degreeTwelveModelBFrontierState227,
      degreeTwelveModelBFrontierState228
    ] := by
  have h_3 : degreeTwelveModelBTopThirdPairedBranch 5 10 3 = [] := by
    rfl
  have h_4 : degreeTwelveModelBTopThirdPairedBranch 5 10 4 = [] := by
    rfl
  have h_9 : degreeTwelveModelBTopThirdPairedBranch 5 10 9 = [] := by
    rfl
  have h_11 : degreeTwelveModelBTopThirdPairedBranch 5 10 11 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 5 10 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_5_10,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 5 10 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 10 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 10 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 10 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 10 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 10 9 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 10 11 6 (by rfl),
    h_3,
    h_4,
    degreeTwelve_modelB_topThirdPaired_data_5_10_6,
    degreeTwelve_modelB_topThirdPaired_data_5_10_7,
    degreeTwelve_modelB_topThirdPaired_data_5_10_8,
    h_9,
    h_11,
    degreeTwelve_modelB_topThirdSuffix_empty 5 10 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_5_11_6 :
    degreeTwelveModelBTopThirdPairedBranch 5 11 6 =
      [degreeTwelveModelBFrontierState229] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_5_11_7 :
    degreeTwelveModelBTopThirdPairedBranch 5 11 7 =
      [degreeTwelveModelBFrontierState230] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_5_11_8 :
    degreeTwelveModelBTopThirdPairedBranch 5 11 8 =
      [degreeTwelveModelBFrontierState231] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_5_11 :
    degreeTwelveModelBTopSecondPairedBranch 5 11 = [
      degreeTwelveModelBFrontierState229,
      degreeTwelveModelBFrontierState230,
      degreeTwelveModelBFrontierState231
    ] := by
  have h_3 : degreeTwelveModelBTopThirdPairedBranch 5 11 3 = [] := by
    rfl
  have h_4 : degreeTwelveModelBTopThirdPairedBranch 5 11 4 = [] := by
    rfl
  have h_9 : degreeTwelveModelBTopThirdPairedBranch 5 11 9 = [] := by
    rfl
  have h_10 : degreeTwelveModelBTopThirdPairedBranch 5 11 10 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 5 11 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_5_11,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 5 11 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 11 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 11 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 11 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 11 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 11 9 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 5 11 10 6 (by rfl),
    h_3,
    h_4,
    degreeTwelve_modelB_topThirdPaired_data_5_11_6,
    degreeTwelve_modelB_topThirdPaired_data_5_11_7,
    degreeTwelve_modelB_topThirdPaired_data_5_11_8,
    h_9,
    h_10,
    degreeTwelve_modelB_topThirdSuffix_empty 5 11 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topSecondFixed_data_6 :
    degreeTwelveModelBTopSecondFixedBranch 6 = [
      degreeTwelveModelBFrontierState232,
      degreeTwelveModelBFrontierState233,
      degreeTwelveModelBFrontierState234,
      degreeTwelveModelBFrontierState235,
      degreeTwelveModelBFrontierState236,
      degreeTwelveModelBFrontierState237,
      degreeTwelveModelBFrontierState238,
      degreeTwelveModelBFrontierState239,
      degreeTwelveModelBFrontierState240,
      degreeTwelveModelBFrontierState241
    ] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_6_2 :
    degreeTwelveModelBTopSecondPairedBranch 6 2 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_6_3_9 :
    degreeTwelveModelBTopThirdPairedBranch 6 3 9 =
      [degreeTwelveModelBFrontierState242] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_6_3_10 :
    degreeTwelveModelBTopThirdPairedBranch 6 3 10 =
      [degreeTwelveModelBFrontierState243] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_6_3_11 :
    degreeTwelveModelBTopThirdPairedBranch 6 3 11 =
      [degreeTwelveModelBFrontierState244] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_6_3 :
    degreeTwelveModelBTopSecondPairedBranch 6 3 = [
      degreeTwelveModelBFrontierState242,
      degreeTwelveModelBFrontierState243,
      degreeTwelveModelBFrontierState244
    ] := by
  have h_4 : degreeTwelveModelBTopThirdPairedBranch 6 3 4 = [] := by
    rfl
  have h_5 : degreeTwelveModelBTopThirdPairedBranch 6 3 5 = [] := by
    rfl
  have h_7 : degreeTwelveModelBTopThirdPairedBranch 6 3 7 = [] := by
    rfl
  have h_8 : degreeTwelveModelBTopThirdPairedBranch 6 3 8 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 6 3 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_6_3,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 6 3 4 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 3 5 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 3 7 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 3 8 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 3 9 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 3 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 3 11 6 (by rfl),
    h_4,
    h_5,
    h_7,
    h_8,
    degreeTwelve_modelB_topThirdPaired_data_6_3_9,
    degreeTwelve_modelB_topThirdPaired_data_6_3_10,
    degreeTwelve_modelB_topThirdPaired_data_6_3_11,
    degreeTwelve_modelB_topThirdSuffix_empty 6 3 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_6_4_9 :
    degreeTwelveModelBTopThirdPairedBranch 6 4 9 =
      [degreeTwelveModelBFrontierState245] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_6_4_10 :
    degreeTwelveModelBTopThirdPairedBranch 6 4 10 =
      [degreeTwelveModelBFrontierState246] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_6_4_11 :
    degreeTwelveModelBTopThirdPairedBranch 6 4 11 =
      [degreeTwelveModelBFrontierState247] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_6_4 :
    degreeTwelveModelBTopSecondPairedBranch 6 4 = [
      degreeTwelveModelBFrontierState245,
      degreeTwelveModelBFrontierState246,
      degreeTwelveModelBFrontierState247
    ] := by
  have h_3 : degreeTwelveModelBTopThirdPairedBranch 6 4 3 = [] := by
    rfl
  have h_5 : degreeTwelveModelBTopThirdPairedBranch 6 4 5 = [] := by
    rfl
  have h_7 : degreeTwelveModelBTopThirdPairedBranch 6 4 7 = [] := by
    rfl
  have h_8 : degreeTwelveModelBTopThirdPairedBranch 6 4 8 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 6 4 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_6_4,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 6 4 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 4 5 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 4 7 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 4 8 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 4 9 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 4 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 4 11 6 (by rfl),
    h_3,
    h_5,
    h_7,
    h_8,
    degreeTwelve_modelB_topThirdPaired_data_6_4_9,
    degreeTwelve_modelB_topThirdPaired_data_6_4_10,
    degreeTwelve_modelB_topThirdPaired_data_6_4_11,
    degreeTwelve_modelB_topThirdSuffix_empty 6 4 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_6_5_9 :
    degreeTwelveModelBTopThirdPairedBranch 6 5 9 =
      [degreeTwelveModelBFrontierState248] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_6_5_10 :
    degreeTwelveModelBTopThirdPairedBranch 6 5 10 =
      [degreeTwelveModelBFrontierState249] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_6_5_11 :
    degreeTwelveModelBTopThirdPairedBranch 6 5 11 =
      [degreeTwelveModelBFrontierState250] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_6_5 :
    degreeTwelveModelBTopSecondPairedBranch 6 5 = [
      degreeTwelveModelBFrontierState248,
      degreeTwelveModelBFrontierState249,
      degreeTwelveModelBFrontierState250
    ] := by
  have h_3 : degreeTwelveModelBTopThirdPairedBranch 6 5 3 = [] := by
    rfl
  have h_4 : degreeTwelveModelBTopThirdPairedBranch 6 5 4 = [] := by
    rfl
  have h_7 : degreeTwelveModelBTopThirdPairedBranch 6 5 7 = [] := by
    rfl
  have h_8 : degreeTwelveModelBTopThirdPairedBranch 6 5 8 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 6 5 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_6_5,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 6 5 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 5 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 5 7 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 5 8 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 5 9 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 5 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 5 11 6 (by rfl),
    h_3,
    h_4,
    h_7,
    h_8,
    degreeTwelve_modelB_topThirdPaired_data_6_5_9,
    degreeTwelve_modelB_topThirdPaired_data_6_5_10,
    degreeTwelve_modelB_topThirdPaired_data_6_5_11,
    degreeTwelve_modelB_topThirdSuffix_empty 6 5 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_6_7 :
    degreeTwelveModelBTopSecondPairedBranch 6 7 = [
      degreeTwelveModelBFrontierState251,
      degreeTwelveModelBFrontierState252,
      degreeTwelveModelBFrontierState253,
      degreeTwelveModelBFrontierState254,
      degreeTwelveModelBFrontierState255,
      degreeTwelveModelBFrontierState256,
      degreeTwelveModelBFrontierState257,
      degreeTwelveModelBFrontierState258,
      degreeTwelveModelBFrontierState259,
      degreeTwelveModelBFrontierState260
    ] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_6_8 :
    degreeTwelveModelBTopSecondPairedBranch 6 8 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_data_6_9 :
    degreeTwelveModelBTopThirdFixedBranch 6 9 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_6_9_3 :
    degreeTwelveModelBTopThirdPairedBranch 6 9 3 =
      [degreeTwelveModelBFrontierState261] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_6_9_4 :
    degreeTwelveModelBTopThirdPairedBranch 6 9 4 =
      [degreeTwelveModelBFrontierState262] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_6_9_5 :
    degreeTwelveModelBTopThirdPairedBranch 6 9 5 =
      [degreeTwelveModelBFrontierState263] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_6_9 :
    degreeTwelveModelBTopSecondPairedBranch 6 9 = [
      degreeTwelveModelBFrontierState261,
      degreeTwelveModelBFrontierState262,
      degreeTwelveModelBFrontierState263
    ] := by
  have h_7 : degreeTwelveModelBTopThirdPairedBranch 6 9 7 = [] := by
    rfl
  have h_8 : degreeTwelveModelBTopThirdPairedBranch 6 9 8 = [] := by
    rfl
  have h_10 : degreeTwelveModelBTopThirdPairedBranch 6 9 10 = [] := by
    rfl
  have h_11 : degreeTwelveModelBTopThirdPairedBranch 6 9 11 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 6 9 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_data_6_9,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 6 9 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 9 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 9 5 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 9 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 9 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 9 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 9 11 6 (by rfl),
    degreeTwelve_modelB_topThirdPaired_data_6_9_3,
    degreeTwelve_modelB_topThirdPaired_data_6_9_4,
    degreeTwelve_modelB_topThirdPaired_data_6_9_5,
    h_7,
    h_8,
    h_10,
    h_11,
    degreeTwelve_modelB_topThirdSuffix_empty 6 9 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_data_6_10 :
    degreeTwelveModelBTopThirdFixedBranch 6 10 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_6_10_3 :
    degreeTwelveModelBTopThirdPairedBranch 6 10 3 =
      [degreeTwelveModelBFrontierState264] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_6_10_4 :
    degreeTwelveModelBTopThirdPairedBranch 6 10 4 =
      [degreeTwelveModelBFrontierState265] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_6_10_5 :
    degreeTwelveModelBTopThirdPairedBranch 6 10 5 =
      [degreeTwelveModelBFrontierState266] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_6_10 :
    degreeTwelveModelBTopSecondPairedBranch 6 10 = [
      degreeTwelveModelBFrontierState264,
      degreeTwelveModelBFrontierState265,
      degreeTwelveModelBFrontierState266
    ] := by
  have h_7 : degreeTwelveModelBTopThirdPairedBranch 6 10 7 = [] := by
    rfl
  have h_8 : degreeTwelveModelBTopThirdPairedBranch 6 10 8 = [] := by
    rfl
  have h_9 : degreeTwelveModelBTopThirdPairedBranch 6 10 9 = [] := by
    rfl
  have h_11 : degreeTwelveModelBTopThirdPairedBranch 6 10 11 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 6 10 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_data_6_10,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 6 10 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 10 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 10 5 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 10 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 10 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 10 9 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 10 11 6 (by rfl),
    degreeTwelve_modelB_topThirdPaired_data_6_10_3,
    degreeTwelve_modelB_topThirdPaired_data_6_10_4,
    degreeTwelve_modelB_topThirdPaired_data_6_10_5,
    h_7,
    h_8,
    h_9,
    h_11,
    degreeTwelve_modelB_topThirdSuffix_empty 6 10 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_data_6_11 :
    degreeTwelveModelBTopThirdFixedBranch 6 11 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_6_11_3 :
    degreeTwelveModelBTopThirdPairedBranch 6 11 3 =
      [degreeTwelveModelBFrontierState267] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_6_11_4 :
    degreeTwelveModelBTopThirdPairedBranch 6 11 4 =
      [degreeTwelveModelBFrontierState268] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_6_11_5 :
    degreeTwelveModelBTopThirdPairedBranch 6 11 5 =
      [degreeTwelveModelBFrontierState269] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_6_11 :
    degreeTwelveModelBTopSecondPairedBranch 6 11 = [
      degreeTwelveModelBFrontierState267,
      degreeTwelveModelBFrontierState268,
      degreeTwelveModelBFrontierState269
    ] := by
  have h_7 : degreeTwelveModelBTopThirdPairedBranch 6 11 7 = [] := by
    rfl
  have h_8 : degreeTwelveModelBTopThirdPairedBranch 6 11 8 = [] := by
    rfl
  have h_9 : degreeTwelveModelBTopThirdPairedBranch 6 11 9 = [] := by
    rfl
  have h_10 : degreeTwelveModelBTopThirdPairedBranch 6 11 10 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 6 11 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_data_6_11,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 6 11 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 11 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 11 5 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 11 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 11 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 11 9 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 6 11 10 6 (by rfl),
    degreeTwelve_modelB_topThirdPaired_data_6_11_3,
    degreeTwelve_modelB_topThirdPaired_data_6_11_4,
    degreeTwelve_modelB_topThirdPaired_data_6_11_5,
    h_7,
    h_8,
    h_9,
    h_10,
    degreeTwelve_modelB_topThirdSuffix_empty 6 11 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topSecondFixed_data_7 :
    degreeTwelveModelBTopSecondFixedBranch 7 = [
      degreeTwelveModelBFrontierState270,
      degreeTwelveModelBFrontierState271,
      degreeTwelveModelBFrontierState272,
      degreeTwelveModelBFrontierState273,
      degreeTwelveModelBFrontierState274,
      degreeTwelveModelBFrontierState275,
      degreeTwelveModelBFrontierState276,
      degreeTwelveModelBFrontierState277,
      degreeTwelveModelBFrontierState278,
      degreeTwelveModelBFrontierState279
    ] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_7_2 :
    degreeTwelveModelBTopSecondPairedBranch 7 2 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_data_7_3 :
    degreeTwelveModelBTopThirdFixedBranch 7 3 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_7_3_9 :
    degreeTwelveModelBTopThirdPairedBranch 7 3 9 =
      [degreeTwelveModelBFrontierState280] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_7_3_10 :
    degreeTwelveModelBTopThirdPairedBranch 7 3 10 =
      [degreeTwelveModelBFrontierState281] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_7_3_11 :
    degreeTwelveModelBTopThirdPairedBranch 7 3 11 =
      [degreeTwelveModelBFrontierState282] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_7_3 :
    degreeTwelveModelBTopSecondPairedBranch 7 3 = [
      degreeTwelveModelBFrontierState280,
      degreeTwelveModelBFrontierState281,
      degreeTwelveModelBFrontierState282
    ] := by
  have h_4 : degreeTwelveModelBTopThirdPairedBranch 7 3 4 = [] := by
    rfl
  have h_5 : degreeTwelveModelBTopThirdPairedBranch 7 3 5 = [] := by
    rfl
  have h_6 : degreeTwelveModelBTopThirdPairedBranch 7 3 6 = [] := by
    rfl
  have h_8 : degreeTwelveModelBTopThirdPairedBranch 7 3 8 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 7 3 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_data_7_3,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 7 3 4 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 3 5 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 3 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 3 8 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 3 9 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 3 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 3 11 6 (by rfl),
    h_4,
    h_5,
    h_6,
    h_8,
    degreeTwelve_modelB_topThirdPaired_data_7_3_9,
    degreeTwelve_modelB_topThirdPaired_data_7_3_10,
    degreeTwelve_modelB_topThirdPaired_data_7_3_11,
    degreeTwelve_modelB_topThirdSuffix_empty 7 3 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_7_4_9 :
    degreeTwelveModelBTopThirdPairedBranch 7 4 9 =
      [degreeTwelveModelBFrontierState283] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_7_4_10 :
    degreeTwelveModelBTopThirdPairedBranch 7 4 10 =
      [degreeTwelveModelBFrontierState284] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_7_4_11 :
    degreeTwelveModelBTopThirdPairedBranch 7 4 11 =
      [degreeTwelveModelBFrontierState285] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_7_4 :
    degreeTwelveModelBTopSecondPairedBranch 7 4 = [
      degreeTwelveModelBFrontierState283,
      degreeTwelveModelBFrontierState284,
      degreeTwelveModelBFrontierState285
    ] := by
  have h_3 : degreeTwelveModelBTopThirdPairedBranch 7 4 3 = [] := by
    rfl
  have h_5 : degreeTwelveModelBTopThirdPairedBranch 7 4 5 = [] := by
    rfl
  have h_6 : degreeTwelveModelBTopThirdPairedBranch 7 4 6 = [] := by
    rfl
  have h_8 : degreeTwelveModelBTopThirdPairedBranch 7 4 8 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 7 4 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_7_4,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 7 4 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 4 5 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 4 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 4 8 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 4 9 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 4 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 4 11 6 (by rfl),
    h_3,
    h_5,
    h_6,
    h_8,
    degreeTwelve_modelB_topThirdPaired_data_7_4_9,
    degreeTwelve_modelB_topThirdPaired_data_7_4_10,
    degreeTwelve_modelB_topThirdPaired_data_7_4_11,
    degreeTwelve_modelB_topThirdSuffix_empty 7 4 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_data_7_5 :
    degreeTwelveModelBTopThirdFixedBranch 7 5 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_7_5_9 :
    degreeTwelveModelBTopThirdPairedBranch 7 5 9 =
      [degreeTwelveModelBFrontierState286] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_7_5_10 :
    degreeTwelveModelBTopThirdPairedBranch 7 5 10 =
      [degreeTwelveModelBFrontierState287] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_7_5_11 :
    degreeTwelveModelBTopThirdPairedBranch 7 5 11 =
      [degreeTwelveModelBFrontierState288] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_7_5 :
    degreeTwelveModelBTopSecondPairedBranch 7 5 = [
      degreeTwelveModelBFrontierState286,
      degreeTwelveModelBFrontierState287,
      degreeTwelveModelBFrontierState288
    ] := by
  have h_3 : degreeTwelveModelBTopThirdPairedBranch 7 5 3 = [] := by
    rfl
  have h_4 : degreeTwelveModelBTopThirdPairedBranch 7 5 4 = [] := by
    rfl
  have h_6 : degreeTwelveModelBTopThirdPairedBranch 7 5 6 = [] := by
    rfl
  have h_8 : degreeTwelveModelBTopThirdPairedBranch 7 5 8 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 7 5 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_data_7_5,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 7 5 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 5 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 5 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 5 8 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 5 9 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 5 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 5 11 6 (by rfl),
    h_3,
    h_4,
    h_6,
    h_8,
    degreeTwelve_modelB_topThirdPaired_data_7_5_9,
    degreeTwelve_modelB_topThirdPaired_data_7_5_10,
    degreeTwelve_modelB_topThirdPaired_data_7_5_11,
    degreeTwelve_modelB_topThirdSuffix_empty 7 5 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_7_6 :
    degreeTwelveModelBTopSecondPairedBranch 7 6 = [] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_7_8 :
    degreeTwelveModelBTopSecondPairedBranch 7 8 = [
      degreeTwelveModelBFrontierState289,
      degreeTwelveModelBFrontierState290,
      degreeTwelveModelBFrontierState291,
      degreeTwelveModelBFrontierState292,
      degreeTwelveModelBFrontierState293,
      degreeTwelveModelBFrontierState294,
      degreeTwelveModelBFrontierState295,
      degreeTwelveModelBFrontierState296,
      degreeTwelveModelBFrontierState297,
      degreeTwelveModelBFrontierState298
    ] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_7_9_3 :
    degreeTwelveModelBTopThirdPairedBranch 7 9 3 =
      [degreeTwelveModelBFrontierState299] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_7_9_4 :
    degreeTwelveModelBTopThirdPairedBranch 7 9 4 =
      [degreeTwelveModelBFrontierState300] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_7_9_5 :
    degreeTwelveModelBTopThirdPairedBranch 7 9 5 =
      [degreeTwelveModelBFrontierState301] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_7_9 :
    degreeTwelveModelBTopSecondPairedBranch 7 9 = [
      degreeTwelveModelBFrontierState299,
      degreeTwelveModelBFrontierState300,
      degreeTwelveModelBFrontierState301
    ] := by
  have h_6 : degreeTwelveModelBTopThirdPairedBranch 7 9 6 = [] := by
    rfl
  have h_8 : degreeTwelveModelBTopThirdPairedBranch 7 9 8 = [] := by
    rfl
  have h_10 : degreeTwelveModelBTopThirdPairedBranch 7 9 10 = [] := by
    rfl
  have h_11 : degreeTwelveModelBTopThirdPairedBranch 7 9 11 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 7 9 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_7_9,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 7 9 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 9 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 9 5 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 9 6 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 9 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 9 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 9 11 6 (by rfl),
    degreeTwelve_modelB_topThirdPaired_data_7_9_3,
    degreeTwelve_modelB_topThirdPaired_data_7_9_4,
    degreeTwelve_modelB_topThirdPaired_data_7_9_5,
    h_6,
    h_8,
    h_10,
    h_11,
    degreeTwelve_modelB_topThirdSuffix_empty 7 9 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_data_7_10 :
    degreeTwelveModelBTopThirdFixedBranch 7 10 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_7_10_3 :
    degreeTwelveModelBTopThirdPairedBranch 7 10 3 =
      [degreeTwelveModelBFrontierState302] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_7_10_4 :
    degreeTwelveModelBTopThirdPairedBranch 7 10 4 =
      [degreeTwelveModelBFrontierState303] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_7_10_5 :
    degreeTwelveModelBTopThirdPairedBranch 7 10 5 =
      [degreeTwelveModelBFrontierState304] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_7_10 :
    degreeTwelveModelBTopSecondPairedBranch 7 10 = [
      degreeTwelveModelBFrontierState302,
      degreeTwelveModelBFrontierState303,
      degreeTwelveModelBFrontierState304
    ] := by
  have h_6 : degreeTwelveModelBTopThirdPairedBranch 7 10 6 = [] := by
    rfl
  have h_8 : degreeTwelveModelBTopThirdPairedBranch 7 10 8 = [] := by
    rfl
  have h_9 : degreeTwelveModelBTopThirdPairedBranch 7 10 9 = [] := by
    rfl
  have h_11 : degreeTwelveModelBTopThirdPairedBranch 7 10 11 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 7 10 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_data_7_10,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 7 10 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 10 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 10 5 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 10 6 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 10 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 10 9 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 10 11 6 (by rfl),
    degreeTwelve_modelB_topThirdPaired_data_7_10_3,
    degreeTwelve_modelB_topThirdPaired_data_7_10_4,
    degreeTwelve_modelB_topThirdPaired_data_7_10_5,
    h_6,
    h_8,
    h_9,
    h_11,
    degreeTwelve_modelB_topThirdSuffix_empty 7 10 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_data_7_11 :
    degreeTwelveModelBTopThirdFixedBranch 7 11 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_7_11_3 :
    degreeTwelveModelBTopThirdPairedBranch 7 11 3 =
      [degreeTwelveModelBFrontierState305] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_7_11_4 :
    degreeTwelveModelBTopThirdPairedBranch 7 11 4 =
      [degreeTwelveModelBFrontierState306] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_7_11_5 :
    degreeTwelveModelBTopThirdPairedBranch 7 11 5 =
      [degreeTwelveModelBFrontierState307] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_7_11 :
    degreeTwelveModelBTopSecondPairedBranch 7 11 = [
      degreeTwelveModelBFrontierState305,
      degreeTwelveModelBFrontierState306,
      degreeTwelveModelBFrontierState307
    ] := by
  have h_6 : degreeTwelveModelBTopThirdPairedBranch 7 11 6 = [] := by
    rfl
  have h_8 : degreeTwelveModelBTopThirdPairedBranch 7 11 8 = [] := by
    rfl
  have h_9 : degreeTwelveModelBTopThirdPairedBranch 7 11 9 = [] := by
    rfl
  have h_10 : degreeTwelveModelBTopThirdPairedBranch 7 11 10 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 7 11 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_data_7_11,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 7 11 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 11 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 11 5 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 11 6 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 11 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 11 9 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 7 11 10 6 (by rfl),
    degreeTwelve_modelB_topThirdPaired_data_7_11_3,
    degreeTwelve_modelB_topThirdPaired_data_7_11_4,
    degreeTwelve_modelB_topThirdPaired_data_7_11_5,
    h_6,
    h_8,
    h_9,
    h_10,
    degreeTwelve_modelB_topThirdSuffix_empty 7 11 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topSecondFixed_data_8 :
    degreeTwelveModelBTopSecondFixedBranch 8 = [
      degreeTwelveModelBFrontierState308,
      degreeTwelveModelBFrontierState309,
      degreeTwelveModelBFrontierState310,
      degreeTwelveModelBFrontierState311,
      degreeTwelveModelBFrontierState312,
      degreeTwelveModelBFrontierState313,
      degreeTwelveModelBFrontierState314,
      degreeTwelveModelBFrontierState315,
      degreeTwelveModelBFrontierState316,
      degreeTwelveModelBFrontierState317
    ] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_8_2 :
    degreeTwelveModelBTopSecondPairedBranch 8 2 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_8_3_9 :
    degreeTwelveModelBTopThirdPairedBranch 8 3 9 =
      [degreeTwelveModelBFrontierState318] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_8_3_10 :
    degreeTwelveModelBTopThirdPairedBranch 8 3 10 =
      [degreeTwelveModelBFrontierState319] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_8_3_11 :
    degreeTwelveModelBTopThirdPairedBranch 8 3 11 =
      [degreeTwelveModelBFrontierState320] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_8_3 :
    degreeTwelveModelBTopSecondPairedBranch 8 3 = [
      degreeTwelveModelBFrontierState318,
      degreeTwelveModelBFrontierState319,
      degreeTwelveModelBFrontierState320
    ] := by
  have h_4 : degreeTwelveModelBTopThirdPairedBranch 8 3 4 = [] := by
    rfl
  have h_5 : degreeTwelveModelBTopThirdPairedBranch 8 3 5 = [] := by
    rfl
  have h_6 : degreeTwelveModelBTopThirdPairedBranch 8 3 6 = [] := by
    rfl
  have h_7 : degreeTwelveModelBTopThirdPairedBranch 8 3 7 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 8 3 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_8_3,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 8 3 4 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 3 5 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 3 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 3 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 3 9 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 3 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 3 11 6 (by rfl),
    h_4,
    h_5,
    h_6,
    h_7,
    degreeTwelve_modelB_topThirdPaired_data_8_3_9,
    degreeTwelve_modelB_topThirdPaired_data_8_3_10,
    degreeTwelve_modelB_topThirdPaired_data_8_3_11,
    degreeTwelve_modelB_topThirdSuffix_empty 8 3 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_8_4_9 :
    degreeTwelveModelBTopThirdPairedBranch 8 4 9 =
      [degreeTwelveModelBFrontierState321] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_8_4_10 :
    degreeTwelveModelBTopThirdPairedBranch 8 4 10 =
      [degreeTwelveModelBFrontierState322] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_8_4_11 :
    degreeTwelveModelBTopThirdPairedBranch 8 4 11 =
      [degreeTwelveModelBFrontierState323] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_8_4 :
    degreeTwelveModelBTopSecondPairedBranch 8 4 = [
      degreeTwelveModelBFrontierState321,
      degreeTwelveModelBFrontierState322,
      degreeTwelveModelBFrontierState323
    ] := by
  have h_3 : degreeTwelveModelBTopThirdPairedBranch 8 4 3 = [] := by
    rfl
  have h_5 : degreeTwelveModelBTopThirdPairedBranch 8 4 5 = [] := by
    rfl
  have h_6 : degreeTwelveModelBTopThirdPairedBranch 8 4 6 = [] := by
    rfl
  have h_7 : degreeTwelveModelBTopThirdPairedBranch 8 4 7 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 8 4 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_8_4,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 8 4 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 4 5 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 4 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 4 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 4 9 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 4 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 4 11 6 (by rfl),
    h_3,
    h_5,
    h_6,
    h_7,
    degreeTwelve_modelB_topThirdPaired_data_8_4_9,
    degreeTwelve_modelB_topThirdPaired_data_8_4_10,
    degreeTwelve_modelB_topThirdPaired_data_8_4_11,
    degreeTwelve_modelB_topThirdSuffix_empty 8 4 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_8_5_9 :
    degreeTwelveModelBTopThirdPairedBranch 8 5 9 =
      [degreeTwelveModelBFrontierState324] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_8_5_10 :
    degreeTwelveModelBTopThirdPairedBranch 8 5 10 =
      [degreeTwelveModelBFrontierState325] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_8_5_11 :
    degreeTwelveModelBTopThirdPairedBranch 8 5 11 =
      [degreeTwelveModelBFrontierState326] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_8_5 :
    degreeTwelveModelBTopSecondPairedBranch 8 5 = [
      degreeTwelveModelBFrontierState324,
      degreeTwelveModelBFrontierState325,
      degreeTwelveModelBFrontierState326
    ] := by
  have h_3 : degreeTwelveModelBTopThirdPairedBranch 8 5 3 = [] := by
    rfl
  have h_4 : degreeTwelveModelBTopThirdPairedBranch 8 5 4 = [] := by
    rfl
  have h_6 : degreeTwelveModelBTopThirdPairedBranch 8 5 6 = [] := by
    rfl
  have h_7 : degreeTwelveModelBTopThirdPairedBranch 8 5 7 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 8 5 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_8_5,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 8 5 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 5 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 5 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 5 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 5 9 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 5 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 5 11 6 (by rfl),
    h_3,
    h_4,
    h_6,
    h_7,
    degreeTwelve_modelB_topThirdPaired_data_8_5_9,
    degreeTwelve_modelB_topThirdPaired_data_8_5_10,
    degreeTwelve_modelB_topThirdPaired_data_8_5_11,
    degreeTwelve_modelB_topThirdSuffix_empty 8 5 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_8_6 :
    degreeTwelveModelBTopSecondPairedBranch 8 6 = [
      degreeTwelveModelBFrontierState327,
      degreeTwelveModelBFrontierState328,
      degreeTwelveModelBFrontierState329,
      degreeTwelveModelBFrontierState330,
      degreeTwelveModelBFrontierState331,
      degreeTwelveModelBFrontierState332,
      degreeTwelveModelBFrontierState333,
      degreeTwelveModelBFrontierState334,
      degreeTwelveModelBFrontierState335,
      degreeTwelveModelBFrontierState336
    ] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_8_7 :
    degreeTwelveModelBTopSecondPairedBranch 8 7 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_data_8_9 :
    degreeTwelveModelBTopThirdFixedBranch 8 9 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_8_9_3 :
    degreeTwelveModelBTopThirdPairedBranch 8 9 3 =
      [degreeTwelveModelBFrontierState337] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_8_9_4 :
    degreeTwelveModelBTopThirdPairedBranch 8 9 4 =
      [degreeTwelveModelBFrontierState338] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_8_9_5 :
    degreeTwelveModelBTopThirdPairedBranch 8 9 5 =
      [degreeTwelveModelBFrontierState339] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_8_9 :
    degreeTwelveModelBTopSecondPairedBranch 8 9 = [
      degreeTwelveModelBFrontierState337,
      degreeTwelveModelBFrontierState338,
      degreeTwelveModelBFrontierState339
    ] := by
  have h_6 : degreeTwelveModelBTopThirdPairedBranch 8 9 6 = [] := by
    rfl
  have h_7 : degreeTwelveModelBTopThirdPairedBranch 8 9 7 = [] := by
    rfl
  have h_10 : degreeTwelveModelBTopThirdPairedBranch 8 9 10 = [] := by
    rfl
  have h_11 : degreeTwelveModelBTopThirdPairedBranch 8 9 11 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 8 9 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_data_8_9,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 8 9 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 9 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 9 5 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 9 6 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 9 7 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 9 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 9 11 6 (by rfl),
    degreeTwelve_modelB_topThirdPaired_data_8_9_3,
    degreeTwelve_modelB_topThirdPaired_data_8_9_4,
    degreeTwelve_modelB_topThirdPaired_data_8_9_5,
    h_6,
    h_7,
    h_10,
    h_11,
    degreeTwelve_modelB_topThirdSuffix_empty 8 9 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_data_8_10 :
    degreeTwelveModelBTopThirdFixedBranch 8 10 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_8_10_3 :
    degreeTwelveModelBTopThirdPairedBranch 8 10 3 =
      [degreeTwelveModelBFrontierState340] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_8_10_4 :
    degreeTwelveModelBTopThirdPairedBranch 8 10 4 =
      [degreeTwelveModelBFrontierState341] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_8_10_5 :
    degreeTwelveModelBTopThirdPairedBranch 8 10 5 =
      [degreeTwelveModelBFrontierState342] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_8_10 :
    degreeTwelveModelBTopSecondPairedBranch 8 10 = [
      degreeTwelveModelBFrontierState340,
      degreeTwelveModelBFrontierState341,
      degreeTwelveModelBFrontierState342
    ] := by
  have h_6 : degreeTwelveModelBTopThirdPairedBranch 8 10 6 = [] := by
    rfl
  have h_7 : degreeTwelveModelBTopThirdPairedBranch 8 10 7 = [] := by
    rfl
  have h_9 : degreeTwelveModelBTopThirdPairedBranch 8 10 9 = [] := by
    rfl
  have h_11 : degreeTwelveModelBTopThirdPairedBranch 8 10 11 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 8 10 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_data_8_10,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 8 10 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 10 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 10 5 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 10 6 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 10 7 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 10 9 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 10 11 6 (by rfl),
    degreeTwelve_modelB_topThirdPaired_data_8_10_3,
    degreeTwelve_modelB_topThirdPaired_data_8_10_4,
    degreeTwelve_modelB_topThirdPaired_data_8_10_5,
    h_6,
    h_7,
    h_9,
    h_11,
    degreeTwelve_modelB_topThirdSuffix_empty 8 10 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_data_8_11 :
    degreeTwelveModelBTopThirdFixedBranch 8 11 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_8_11_3 :
    degreeTwelveModelBTopThirdPairedBranch 8 11 3 =
      [degreeTwelveModelBFrontierState343] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_8_11_4 :
    degreeTwelveModelBTopThirdPairedBranch 8 11 4 =
      [degreeTwelveModelBFrontierState344] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_8_11_5 :
    degreeTwelveModelBTopThirdPairedBranch 8 11 5 =
      [degreeTwelveModelBFrontierState345] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_8_11 :
    degreeTwelveModelBTopSecondPairedBranch 8 11 = [
      degreeTwelveModelBFrontierState343,
      degreeTwelveModelBFrontierState344,
      degreeTwelveModelBFrontierState345
    ] := by
  have h_6 : degreeTwelveModelBTopThirdPairedBranch 8 11 6 = [] := by
    rfl
  have h_7 : degreeTwelveModelBTopThirdPairedBranch 8 11 7 = [] := by
    rfl
  have h_9 : degreeTwelveModelBTopThirdPairedBranch 8 11 9 = [] := by
    rfl
  have h_10 : degreeTwelveModelBTopThirdPairedBranch 8 11 10 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 8 11 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_data_8_11,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 8 11 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 11 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 11 5 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 11 6 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 11 7 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 11 9 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 8 11 10 6 (by rfl),
    degreeTwelve_modelB_topThirdPaired_data_8_11_3,
    degreeTwelve_modelB_topThirdPaired_data_8_11_4,
    degreeTwelve_modelB_topThirdPaired_data_8_11_5,
    h_6,
    h_7,
    h_9,
    h_10,
    degreeTwelve_modelB_topThirdSuffix_empty 8 11 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topSecondFixed_data_9 :
    degreeTwelveModelBTopSecondFixedBranch 9 = [
      degreeTwelveModelBFrontierState346,
      degreeTwelveModelBFrontierState347,
      degreeTwelveModelBFrontierState348,
      degreeTwelveModelBFrontierState349,
      degreeTwelveModelBFrontierState350,
      degreeTwelveModelBFrontierState351,
      degreeTwelveModelBFrontierState352,
      degreeTwelveModelBFrontierState353,
      degreeTwelveModelBFrontierState354,
      degreeTwelveModelBFrontierState355
    ] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_9_2 :
    degreeTwelveModelBTopSecondPairedBranch 9 2 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_9_3_6 :
    degreeTwelveModelBTopThirdPairedBranch 9 3 6 =
      [degreeTwelveModelBFrontierState356] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_9_3_7 :
    degreeTwelveModelBTopThirdPairedBranch 9 3 7 =
      [degreeTwelveModelBFrontierState357] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_9_3_8 :
    degreeTwelveModelBTopThirdPairedBranch 9 3 8 =
      [degreeTwelveModelBFrontierState358] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_9_3 :
    degreeTwelveModelBTopSecondPairedBranch 9 3 = [
      degreeTwelveModelBFrontierState356,
      degreeTwelveModelBFrontierState357,
      degreeTwelveModelBFrontierState358
    ] := by
  have h_4 : degreeTwelveModelBTopThirdPairedBranch 9 3 4 = [] := by
    rfl
  have h_5 : degreeTwelveModelBTopThirdPairedBranch 9 3 5 = [] := by
    rfl
  have h_10 : degreeTwelveModelBTopThirdPairedBranch 9 3 10 = [] := by
    rfl
  have h_11 : degreeTwelveModelBTopThirdPairedBranch 9 3 11 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 9 3 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_9_3,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 9 3 4 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 3 5 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 3 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 3 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 3 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 3 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 3 11 6 (by rfl),
    h_4,
    h_5,
    degreeTwelve_modelB_topThirdPaired_data_9_3_6,
    degreeTwelve_modelB_topThirdPaired_data_9_3_7,
    degreeTwelve_modelB_topThirdPaired_data_9_3_8,
    h_10,
    h_11,
    degreeTwelve_modelB_topThirdSuffix_empty 9 3 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_9_4_6 :
    degreeTwelveModelBTopThirdPairedBranch 9 4 6 =
      [degreeTwelveModelBFrontierState359] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_9_4_7 :
    degreeTwelveModelBTopThirdPairedBranch 9 4 7 =
      [degreeTwelveModelBFrontierState360] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_9_4_8 :
    degreeTwelveModelBTopThirdPairedBranch 9 4 8 =
      [degreeTwelveModelBFrontierState361] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_9_4 :
    degreeTwelveModelBTopSecondPairedBranch 9 4 = [
      degreeTwelveModelBFrontierState359,
      degreeTwelveModelBFrontierState360,
      degreeTwelveModelBFrontierState361
    ] := by
  have h_3 : degreeTwelveModelBTopThirdPairedBranch 9 4 3 = [] := by
    rfl
  have h_5 : degreeTwelveModelBTopThirdPairedBranch 9 4 5 = [] := by
    rfl
  have h_10 : degreeTwelveModelBTopThirdPairedBranch 9 4 10 = [] := by
    rfl
  have h_11 : degreeTwelveModelBTopThirdPairedBranch 9 4 11 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 9 4 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_9_4,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 9 4 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 4 5 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 4 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 4 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 4 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 4 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 4 11 6 (by rfl),
    h_3,
    h_5,
    degreeTwelve_modelB_topThirdPaired_data_9_4_6,
    degreeTwelve_modelB_topThirdPaired_data_9_4_7,
    degreeTwelve_modelB_topThirdPaired_data_9_4_8,
    h_10,
    h_11,
    degreeTwelve_modelB_topThirdSuffix_empty 9 4 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_9_5_6 :
    degreeTwelveModelBTopThirdPairedBranch 9 5 6 =
      [degreeTwelveModelBFrontierState362] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_9_5_7 :
    degreeTwelveModelBTopThirdPairedBranch 9 5 7 =
      [degreeTwelveModelBFrontierState363] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_9_5_8 :
    degreeTwelveModelBTopThirdPairedBranch 9 5 8 =
      [degreeTwelveModelBFrontierState364] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_9_5 :
    degreeTwelveModelBTopSecondPairedBranch 9 5 = [
      degreeTwelveModelBFrontierState362,
      degreeTwelveModelBFrontierState363,
      degreeTwelveModelBFrontierState364
    ] := by
  have h_3 : degreeTwelveModelBTopThirdPairedBranch 9 5 3 = [] := by
    rfl
  have h_4 : degreeTwelveModelBTopThirdPairedBranch 9 5 4 = [] := by
    rfl
  have h_10 : degreeTwelveModelBTopThirdPairedBranch 9 5 10 = [] := by
    rfl
  have h_11 : degreeTwelveModelBTopThirdPairedBranch 9 5 11 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 9 5 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_9_5,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 9 5 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 5 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 5 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 5 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 5 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 5 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 5 11 6 (by rfl),
    h_3,
    h_4,
    degreeTwelve_modelB_topThirdPaired_data_9_5_6,
    degreeTwelve_modelB_topThirdPaired_data_9_5_7,
    degreeTwelve_modelB_topThirdPaired_data_9_5_8,
    h_10,
    h_11,
    degreeTwelve_modelB_topThirdSuffix_empty 9 5 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_data_9_6 :
    degreeTwelveModelBTopThirdFixedBranch 9 6 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_9_6_3 :
    degreeTwelveModelBTopThirdPairedBranch 9 6 3 =
      [degreeTwelveModelBFrontierState365] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_9_6_4 :
    degreeTwelveModelBTopThirdPairedBranch 9 6 4 =
      [degreeTwelveModelBFrontierState366] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_9_6_5 :
    degreeTwelveModelBTopThirdPairedBranch 9 6 5 =
      [degreeTwelveModelBFrontierState367] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_9_6 :
    degreeTwelveModelBTopSecondPairedBranch 9 6 = [
      degreeTwelveModelBFrontierState365,
      degreeTwelveModelBFrontierState366,
      degreeTwelveModelBFrontierState367
    ] := by
  have h_7 : degreeTwelveModelBTopThirdPairedBranch 9 6 7 = [] := by
    rfl
  have h_8 : degreeTwelveModelBTopThirdPairedBranch 9 6 8 = [] := by
    rfl
  have h_10 : degreeTwelveModelBTopThirdPairedBranch 9 6 10 = [] := by
    rfl
  have h_11 : degreeTwelveModelBTopThirdPairedBranch 9 6 11 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 9 6 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_data_9_6,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 9 6 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 6 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 6 5 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 6 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 6 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 6 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 6 11 6 (by rfl),
    degreeTwelve_modelB_topThirdPaired_data_9_6_3,
    degreeTwelve_modelB_topThirdPaired_data_9_6_4,
    degreeTwelve_modelB_topThirdPaired_data_9_6_5,
    h_7,
    h_8,
    h_10,
    h_11,
    degreeTwelve_modelB_topThirdSuffix_empty 9 6 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_data_9_7 :
    degreeTwelveModelBTopThirdFixedBranch 9 7 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_9_7_3 :
    degreeTwelveModelBTopThirdPairedBranch 9 7 3 =
      [degreeTwelveModelBFrontierState368] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_9_7_4 :
    degreeTwelveModelBTopThirdPairedBranch 9 7 4 =
      [degreeTwelveModelBFrontierState369] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_9_7_5 :
    degreeTwelveModelBTopThirdPairedBranch 9 7 5 =
      [degreeTwelveModelBFrontierState370] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_9_7 :
    degreeTwelveModelBTopSecondPairedBranch 9 7 = [
      degreeTwelveModelBFrontierState368,
      degreeTwelveModelBFrontierState369,
      degreeTwelveModelBFrontierState370
    ] := by
  have h_6 : degreeTwelveModelBTopThirdPairedBranch 9 7 6 = [] := by
    rfl
  have h_8 : degreeTwelveModelBTopThirdPairedBranch 9 7 8 = [] := by
    rfl
  have h_10 : degreeTwelveModelBTopThirdPairedBranch 9 7 10 = [] := by
    rfl
  have h_11 : degreeTwelveModelBTopThirdPairedBranch 9 7 11 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 9 7 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_data_9_7,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 9 7 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 7 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 7 5 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 7 6 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 7 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 7 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 7 11 6 (by rfl),
    degreeTwelve_modelB_topThirdPaired_data_9_7_3,
    degreeTwelve_modelB_topThirdPaired_data_9_7_4,
    degreeTwelve_modelB_topThirdPaired_data_9_7_5,
    h_6,
    h_8,
    h_10,
    h_11,
    degreeTwelve_modelB_topThirdSuffix_empty 9 7 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_data_9_8 :
    degreeTwelveModelBTopThirdFixedBranch 9 8 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_9_8_3 :
    degreeTwelveModelBTopThirdPairedBranch 9 8 3 =
      [degreeTwelveModelBFrontierState371] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_9_8_4 :
    degreeTwelveModelBTopThirdPairedBranch 9 8 4 =
      [degreeTwelveModelBFrontierState372] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_9_8_5 :
    degreeTwelveModelBTopThirdPairedBranch 9 8 5 =
      [degreeTwelveModelBFrontierState373] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_9_8 :
    degreeTwelveModelBTopSecondPairedBranch 9 8 = [
      degreeTwelveModelBFrontierState371,
      degreeTwelveModelBFrontierState372,
      degreeTwelveModelBFrontierState373
    ] := by
  have h_6 : degreeTwelveModelBTopThirdPairedBranch 9 8 6 = [] := by
    rfl
  have h_7 : degreeTwelveModelBTopThirdPairedBranch 9 8 7 = [] := by
    rfl
  have h_10 : degreeTwelveModelBTopThirdPairedBranch 9 8 10 = [] := by
    rfl
  have h_11 : degreeTwelveModelBTopThirdPairedBranch 9 8 11 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 9 8 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_data_9_8,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 9 8 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 8 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 8 5 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 8 6 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 8 7 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 8 10 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 9 8 11 6 (by rfl),
    degreeTwelve_modelB_topThirdPaired_data_9_8_3,
    degreeTwelve_modelB_topThirdPaired_data_9_8_4,
    degreeTwelve_modelB_topThirdPaired_data_9_8_5,
    h_6,
    h_7,
    h_10,
    h_11,
    degreeTwelve_modelB_topThirdSuffix_empty 9 8 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_9_10 :
    degreeTwelveModelBTopSecondPairedBranch 9 10 = [
      degreeTwelveModelBFrontierState374,
      degreeTwelveModelBFrontierState375,
      degreeTwelveModelBFrontierState376,
      degreeTwelveModelBFrontierState377,
      degreeTwelveModelBFrontierState378,
      degreeTwelveModelBFrontierState379,
      degreeTwelveModelBFrontierState380,
      degreeTwelveModelBFrontierState381,
      degreeTwelveModelBFrontierState382,
      degreeTwelveModelBFrontierState383
    ] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_9_11 :
    degreeTwelveModelBTopSecondPairedBranch 9 11 = [] := by
  rfl

theorem degreeTwelve_modelB_topSecondFixed_data_10 :
    degreeTwelveModelBTopSecondFixedBranch 10 = [
      degreeTwelveModelBFrontierState384,
      degreeTwelveModelBFrontierState385,
      degreeTwelveModelBFrontierState386,
      degreeTwelveModelBFrontierState387,
      degreeTwelveModelBFrontierState388,
      degreeTwelveModelBFrontierState389,
      degreeTwelveModelBFrontierState390,
      degreeTwelveModelBFrontierState391,
      degreeTwelveModelBFrontierState392,
      degreeTwelveModelBFrontierState393
    ] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_10_2 :
    degreeTwelveModelBTopSecondPairedBranch 10 2 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_data_10_3 :
    degreeTwelveModelBTopThirdFixedBranch 10 3 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_10_3_6 :
    degreeTwelveModelBTopThirdPairedBranch 10 3 6 =
      [degreeTwelveModelBFrontierState394] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_10_3_7 :
    degreeTwelveModelBTopThirdPairedBranch 10 3 7 =
      [degreeTwelveModelBFrontierState395] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_10_3_8 :
    degreeTwelveModelBTopThirdPairedBranch 10 3 8 =
      [degreeTwelveModelBFrontierState396] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_10_3 :
    degreeTwelveModelBTopSecondPairedBranch 10 3 = [
      degreeTwelveModelBFrontierState394,
      degreeTwelveModelBFrontierState395,
      degreeTwelveModelBFrontierState396
    ] := by
  have h_4 : degreeTwelveModelBTopThirdPairedBranch 10 3 4 = [] := by
    rfl
  have h_5 : degreeTwelveModelBTopThirdPairedBranch 10 3 5 = [] := by
    rfl
  have h_9 : degreeTwelveModelBTopThirdPairedBranch 10 3 9 = [] := by
    rfl
  have h_11 : degreeTwelveModelBTopThirdPairedBranch 10 3 11 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 10 3 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_data_10_3,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 10 3 4 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 3 5 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 3 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 3 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 3 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 3 9 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 3 11 6 (by rfl),
    h_4,
    h_5,
    degreeTwelve_modelB_topThirdPaired_data_10_3_6,
    degreeTwelve_modelB_topThirdPaired_data_10_3_7,
    degreeTwelve_modelB_topThirdPaired_data_10_3_8,
    h_9,
    h_11,
    degreeTwelve_modelB_topThirdSuffix_empty 10 3 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_data_10_4 :
    degreeTwelveModelBTopThirdFixedBranch 10 4 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_10_4_6 :
    degreeTwelveModelBTopThirdPairedBranch 10 4 6 =
      [degreeTwelveModelBFrontierState397] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_10_4_7 :
    degreeTwelveModelBTopThirdPairedBranch 10 4 7 =
      [degreeTwelveModelBFrontierState398] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_10_4_8 :
    degreeTwelveModelBTopThirdPairedBranch 10 4 8 =
      [degreeTwelveModelBFrontierState399] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_10_4 :
    degreeTwelveModelBTopSecondPairedBranch 10 4 = [
      degreeTwelveModelBFrontierState397,
      degreeTwelveModelBFrontierState398,
      degreeTwelveModelBFrontierState399
    ] := by
  have h_3 : degreeTwelveModelBTopThirdPairedBranch 10 4 3 = [] := by
    rfl
  have h_5 : degreeTwelveModelBTopThirdPairedBranch 10 4 5 = [] := by
    rfl
  have h_9 : degreeTwelveModelBTopThirdPairedBranch 10 4 9 = [] := by
    rfl
  have h_11 : degreeTwelveModelBTopThirdPairedBranch 10 4 11 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 10 4 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_data_10_4,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 10 4 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 4 5 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 4 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 4 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 4 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 4 9 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 4 11 6 (by rfl),
    h_3,
    h_5,
    degreeTwelve_modelB_topThirdPaired_data_10_4_6,
    degreeTwelve_modelB_topThirdPaired_data_10_4_7,
    degreeTwelve_modelB_topThirdPaired_data_10_4_8,
    h_9,
    h_11,
    degreeTwelve_modelB_topThirdSuffix_empty 10 4 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_data_10_5 :
    degreeTwelveModelBTopThirdFixedBranch 10 5 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_10_5_6 :
    degreeTwelveModelBTopThirdPairedBranch 10 5 6 =
      [degreeTwelveModelBFrontierState400] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_10_5_7 :
    degreeTwelveModelBTopThirdPairedBranch 10 5 7 =
      [degreeTwelveModelBFrontierState401] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_10_5_8 :
    degreeTwelveModelBTopThirdPairedBranch 10 5 8 =
      [degreeTwelveModelBFrontierState402] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_10_5 :
    degreeTwelveModelBTopSecondPairedBranch 10 5 = [
      degreeTwelveModelBFrontierState400,
      degreeTwelveModelBFrontierState401,
      degreeTwelveModelBFrontierState402
    ] := by
  have h_3 : degreeTwelveModelBTopThirdPairedBranch 10 5 3 = [] := by
    rfl
  have h_4 : degreeTwelveModelBTopThirdPairedBranch 10 5 4 = [] := by
    rfl
  have h_9 : degreeTwelveModelBTopThirdPairedBranch 10 5 9 = [] := by
    rfl
  have h_11 : degreeTwelveModelBTopThirdPairedBranch 10 5 11 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 10 5 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_data_10_5,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 10 5 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 5 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 5 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 5 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 5 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 5 9 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 5 11 6 (by rfl),
    h_3,
    h_4,
    degreeTwelve_modelB_topThirdPaired_data_10_5_6,
    degreeTwelve_modelB_topThirdPaired_data_10_5_7,
    degreeTwelve_modelB_topThirdPaired_data_10_5_8,
    h_9,
    h_11,
    degreeTwelve_modelB_topThirdSuffix_empty 10 5 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_data_10_6 :
    degreeTwelveModelBTopThirdFixedBranch 10 6 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_10_6_3 :
    degreeTwelveModelBTopThirdPairedBranch 10 6 3 =
      [degreeTwelveModelBFrontierState403] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_10_6_4 :
    degreeTwelveModelBTopThirdPairedBranch 10 6 4 =
      [degreeTwelveModelBFrontierState404] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_10_6_5 :
    degreeTwelveModelBTopThirdPairedBranch 10 6 5 =
      [degreeTwelveModelBFrontierState405] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_10_6 :
    degreeTwelveModelBTopSecondPairedBranch 10 6 = [
      degreeTwelveModelBFrontierState403,
      degreeTwelveModelBFrontierState404,
      degreeTwelveModelBFrontierState405
    ] := by
  have h_7 : degreeTwelveModelBTopThirdPairedBranch 10 6 7 = [] := by
    rfl
  have h_8 : degreeTwelveModelBTopThirdPairedBranch 10 6 8 = [] := by
    rfl
  have h_9 : degreeTwelveModelBTopThirdPairedBranch 10 6 9 = [] := by
    rfl
  have h_11 : degreeTwelveModelBTopThirdPairedBranch 10 6 11 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 10 6 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_data_10_6,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 10 6 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 6 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 6 5 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 6 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 6 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 6 9 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 6 11 6 (by rfl),
    degreeTwelve_modelB_topThirdPaired_data_10_6_3,
    degreeTwelve_modelB_topThirdPaired_data_10_6_4,
    degreeTwelve_modelB_topThirdPaired_data_10_6_5,
    h_7,
    h_8,
    h_9,
    h_11,
    degreeTwelve_modelB_topThirdSuffix_empty 10 6 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_data_10_7 :
    degreeTwelveModelBTopThirdFixedBranch 10 7 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_10_7_3 :
    degreeTwelveModelBTopThirdPairedBranch 10 7 3 =
      [degreeTwelveModelBFrontierState406] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_10_7_4 :
    degreeTwelveModelBTopThirdPairedBranch 10 7 4 =
      [degreeTwelveModelBFrontierState407] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_10_7_5 :
    degreeTwelveModelBTopThirdPairedBranch 10 7 5 =
      [degreeTwelveModelBFrontierState408] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_10_7 :
    degreeTwelveModelBTopSecondPairedBranch 10 7 = [
      degreeTwelveModelBFrontierState406,
      degreeTwelveModelBFrontierState407,
      degreeTwelveModelBFrontierState408
    ] := by
  have h_6 : degreeTwelveModelBTopThirdPairedBranch 10 7 6 = [] := by
    rfl
  have h_8 : degreeTwelveModelBTopThirdPairedBranch 10 7 8 = [] := by
    rfl
  have h_9 : degreeTwelveModelBTopThirdPairedBranch 10 7 9 = [] := by
    rfl
  have h_11 : degreeTwelveModelBTopThirdPairedBranch 10 7 11 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 10 7 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_data_10_7,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 10 7 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 7 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 7 5 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 7 6 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 7 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 7 9 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 7 11 6 (by rfl),
    degreeTwelve_modelB_topThirdPaired_data_10_7_3,
    degreeTwelve_modelB_topThirdPaired_data_10_7_4,
    degreeTwelve_modelB_topThirdPaired_data_10_7_5,
    h_6,
    h_8,
    h_9,
    h_11,
    degreeTwelve_modelB_topThirdSuffix_empty 10 7 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_data_10_8 :
    degreeTwelveModelBTopThirdFixedBranch 10 8 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_10_8_3 :
    degreeTwelveModelBTopThirdPairedBranch 10 8 3 =
      [degreeTwelveModelBFrontierState409] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_10_8_4 :
    degreeTwelveModelBTopThirdPairedBranch 10 8 4 =
      [degreeTwelveModelBFrontierState410] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_10_8_5 :
    degreeTwelveModelBTopThirdPairedBranch 10 8 5 =
      [degreeTwelveModelBFrontierState411] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_10_8 :
    degreeTwelveModelBTopSecondPairedBranch 10 8 = [
      degreeTwelveModelBFrontierState409,
      degreeTwelveModelBFrontierState410,
      degreeTwelveModelBFrontierState411
    ] := by
  have h_6 : degreeTwelveModelBTopThirdPairedBranch 10 8 6 = [] := by
    rfl
  have h_7 : degreeTwelveModelBTopThirdPairedBranch 10 8 7 = [] := by
    rfl
  have h_9 : degreeTwelveModelBTopThirdPairedBranch 10 8 9 = [] := by
    rfl
  have h_11 : degreeTwelveModelBTopThirdPairedBranch 10 8 11 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 10 8 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_data_10_8,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 10 8 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 8 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 8 5 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 8 6 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 8 7 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 8 9 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 10 8 11 6 (by rfl),
    degreeTwelve_modelB_topThirdPaired_data_10_8_3,
    degreeTwelve_modelB_topThirdPaired_data_10_8_4,
    degreeTwelve_modelB_topThirdPaired_data_10_8_5,
    h_6,
    h_7,
    h_9,
    h_11,
    degreeTwelve_modelB_topThirdSuffix_empty 10 8 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_10_9 :
    degreeTwelveModelBTopSecondPairedBranch 10 9 = [] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_10_11 :
    degreeTwelveModelBTopSecondPairedBranch 10 11 = [
      degreeTwelveModelBFrontierState412,
      degreeTwelveModelBFrontierState413,
      degreeTwelveModelBFrontierState414,
      degreeTwelveModelBFrontierState415,
      degreeTwelveModelBFrontierState416,
      degreeTwelveModelBFrontierState417,
      degreeTwelveModelBFrontierState418,
      degreeTwelveModelBFrontierState419,
      degreeTwelveModelBFrontierState420,
      degreeTwelveModelBFrontierState421
    ] := by
  rfl

theorem degreeTwelve_modelB_topSecondFixed_data_11 :
    degreeTwelveModelBTopSecondFixedBranch 11 = [
      degreeTwelveModelBFrontierState422,
      degreeTwelveModelBFrontierState423,
      degreeTwelveModelBFrontierState424,
      degreeTwelveModelBFrontierState425,
      degreeTwelveModelBFrontierState426,
      degreeTwelveModelBFrontierState427,
      degreeTwelveModelBFrontierState428,
      degreeTwelveModelBFrontierState429,
      degreeTwelveModelBFrontierState430,
      degreeTwelveModelBFrontierState431
    ] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_11_2 :
    degreeTwelveModelBTopSecondPairedBranch 11 2 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_11_3_6 :
    degreeTwelveModelBTopThirdPairedBranch 11 3 6 =
      [degreeTwelveModelBFrontierState432] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_11_3_7 :
    degreeTwelveModelBTopThirdPairedBranch 11 3 7 =
      [degreeTwelveModelBFrontierState433] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_11_3_8 :
    degreeTwelveModelBTopThirdPairedBranch 11 3 8 =
      [degreeTwelveModelBFrontierState434] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_11_3 :
    degreeTwelveModelBTopSecondPairedBranch 11 3 = [
      degreeTwelveModelBFrontierState432,
      degreeTwelveModelBFrontierState433,
      degreeTwelveModelBFrontierState434
    ] := by
  have h_4 : degreeTwelveModelBTopThirdPairedBranch 11 3 4 = [] := by
    rfl
  have h_5 : degreeTwelveModelBTopThirdPairedBranch 11 3 5 = [] := by
    rfl
  have h_9 : degreeTwelveModelBTopThirdPairedBranch 11 3 9 = [] := by
    rfl
  have h_10 : degreeTwelveModelBTopThirdPairedBranch 11 3 10 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 11 3 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_11_3,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 11 3 4 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 3 5 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 3 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 3 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 3 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 3 9 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 3 10 6 (by rfl),
    h_4,
    h_5,
    degreeTwelve_modelB_topThirdPaired_data_11_3_6,
    degreeTwelve_modelB_topThirdPaired_data_11_3_7,
    degreeTwelve_modelB_topThirdPaired_data_11_3_8,
    h_9,
    h_10,
    degreeTwelve_modelB_topThirdSuffix_empty 11 3 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_data_11_4 :
    degreeTwelveModelBTopThirdFixedBranch 11 4 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_11_4_6 :
    degreeTwelveModelBTopThirdPairedBranch 11 4 6 =
      [degreeTwelveModelBFrontierState435] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_11_4_7 :
    degreeTwelveModelBTopThirdPairedBranch 11 4 7 =
      [degreeTwelveModelBFrontierState436] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_11_4_8 :
    degreeTwelveModelBTopThirdPairedBranch 11 4 8 =
      [degreeTwelveModelBFrontierState437] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_11_4 :
    degreeTwelveModelBTopSecondPairedBranch 11 4 = [
      degreeTwelveModelBFrontierState435,
      degreeTwelveModelBFrontierState436,
      degreeTwelveModelBFrontierState437
    ] := by
  have h_3 : degreeTwelveModelBTopThirdPairedBranch 11 4 3 = [] := by
    rfl
  have h_5 : degreeTwelveModelBTopThirdPairedBranch 11 4 5 = [] := by
    rfl
  have h_9 : degreeTwelveModelBTopThirdPairedBranch 11 4 9 = [] := by
    rfl
  have h_10 : degreeTwelveModelBTopThirdPairedBranch 11 4 10 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 11 4 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_data_11_4,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 11 4 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 4 5 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 4 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 4 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 4 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 4 9 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 4 10 6 (by rfl),
    h_3,
    h_5,
    degreeTwelve_modelB_topThirdPaired_data_11_4_6,
    degreeTwelve_modelB_topThirdPaired_data_11_4_7,
    degreeTwelve_modelB_topThirdPaired_data_11_4_8,
    h_9,
    h_10,
    degreeTwelve_modelB_topThirdSuffix_empty 11 4 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_11_5_6 :
    degreeTwelveModelBTopThirdPairedBranch 11 5 6 =
      [degreeTwelveModelBFrontierState438] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_11_5_7 :
    degreeTwelveModelBTopThirdPairedBranch 11 5 7 =
      [degreeTwelveModelBFrontierState439] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_11_5_8 :
    degreeTwelveModelBTopThirdPairedBranch 11 5 8 =
      [degreeTwelveModelBFrontierState440] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_11_5 :
    degreeTwelveModelBTopSecondPairedBranch 11 5 = [
      degreeTwelveModelBFrontierState438,
      degreeTwelveModelBFrontierState439,
      degreeTwelveModelBFrontierState440
    ] := by
  have h_3 : degreeTwelveModelBTopThirdPairedBranch 11 5 3 = [] := by
    rfl
  have h_4 : degreeTwelveModelBTopThirdPairedBranch 11 5 4 = [] := by
    rfl
  have h_9 : degreeTwelveModelBTopThirdPairedBranch 11 5 9 = [] := by
    rfl
  have h_10 : degreeTwelveModelBTopThirdPairedBranch 11 5 10 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 11 5 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_11_5,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 11 5 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 5 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 5 6 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 5 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 5 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 5 9 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 5 10 6 (by rfl),
    h_3,
    h_4,
    degreeTwelve_modelB_topThirdPaired_data_11_5_6,
    degreeTwelve_modelB_topThirdPaired_data_11_5_7,
    degreeTwelve_modelB_topThirdPaired_data_11_5_8,
    h_9,
    h_10,
    degreeTwelve_modelB_topThirdSuffix_empty 11 5 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_data_11_6 :
    degreeTwelveModelBTopThirdFixedBranch 11 6 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_11_6_3 :
    degreeTwelveModelBTopThirdPairedBranch 11 6 3 =
      [degreeTwelveModelBFrontierState441] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_11_6_4 :
    degreeTwelveModelBTopThirdPairedBranch 11 6 4 =
      [degreeTwelveModelBFrontierState442] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_11_6_5 :
    degreeTwelveModelBTopThirdPairedBranch 11 6 5 =
      [degreeTwelveModelBFrontierState443] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_11_6 :
    degreeTwelveModelBTopSecondPairedBranch 11 6 = [
      degreeTwelveModelBFrontierState441,
      degreeTwelveModelBFrontierState442,
      degreeTwelveModelBFrontierState443
    ] := by
  have h_7 : degreeTwelveModelBTopThirdPairedBranch 11 6 7 = [] := by
    rfl
  have h_8 : degreeTwelveModelBTopThirdPairedBranch 11 6 8 = [] := by
    rfl
  have h_9 : degreeTwelveModelBTopThirdPairedBranch 11 6 9 = [] := by
    rfl
  have h_10 : degreeTwelveModelBTopThirdPairedBranch 11 6 10 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 11 6 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_data_11_6,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 11 6 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 6 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 6 5 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 6 7 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 6 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 6 9 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 6 10 6 (by rfl),
    degreeTwelve_modelB_topThirdPaired_data_11_6_3,
    degreeTwelve_modelB_topThirdPaired_data_11_6_4,
    degreeTwelve_modelB_topThirdPaired_data_11_6_5,
    h_7,
    h_8,
    h_9,
    h_10,
    degreeTwelve_modelB_topThirdSuffix_empty 11 6 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_data_11_7 :
    degreeTwelveModelBTopThirdFixedBranch 11 7 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_11_7_3 :
    degreeTwelveModelBTopThirdPairedBranch 11 7 3 =
      [degreeTwelveModelBFrontierState444] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_11_7_4 :
    degreeTwelveModelBTopThirdPairedBranch 11 7 4 =
      [degreeTwelveModelBFrontierState445] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_11_7_5 :
    degreeTwelveModelBTopThirdPairedBranch 11 7 5 =
      [degreeTwelveModelBFrontierState446] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_11_7 :
    degreeTwelveModelBTopSecondPairedBranch 11 7 = [
      degreeTwelveModelBFrontierState444,
      degreeTwelveModelBFrontierState445,
      degreeTwelveModelBFrontierState446
    ] := by
  have h_6 : degreeTwelveModelBTopThirdPairedBranch 11 7 6 = [] := by
    rfl
  have h_8 : degreeTwelveModelBTopThirdPairedBranch 11 7 8 = [] := by
    rfl
  have h_9 : degreeTwelveModelBTopThirdPairedBranch 11 7 9 = [] := by
    rfl
  have h_10 : degreeTwelveModelBTopThirdPairedBranch 11 7 10 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 11 7 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_data_11_7,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 11 7 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 7 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 7 5 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 7 6 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 7 8 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 7 9 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 7 10 6 (by rfl),
    degreeTwelve_modelB_topThirdPaired_data_11_7_3,
    degreeTwelve_modelB_topThirdPaired_data_11_7_4,
    degreeTwelve_modelB_topThirdPaired_data_11_7_5,
    h_6,
    h_8,
    h_9,
    h_10,
    degreeTwelve_modelB_topThirdSuffix_empty 11 7 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topThirdFixed_empty_data_11_8 :
    degreeTwelveModelBTopThirdFixedBranch 11 8 = [] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_11_8_3 :
    degreeTwelveModelBTopThirdPairedBranch 11 8 3 =
      [degreeTwelveModelBFrontierState447] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_11_8_4 :
    degreeTwelveModelBTopThirdPairedBranch 11 8 4 =
      [degreeTwelveModelBFrontierState448] := by
  rfl

theorem degreeTwelve_modelB_topThirdPaired_data_11_8_5 :
    degreeTwelveModelBTopThirdPairedBranch 11 8 5 =
      [degreeTwelveModelBFrontierState449] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_11_8 :
    degreeTwelveModelBTopSecondPairedBranch 11 8 = [
      degreeTwelveModelBFrontierState447,
      degreeTwelveModelBFrontierState448,
      degreeTwelveModelBFrontierState449
    ] := by
  have h_6 : degreeTwelveModelBTopThirdPairedBranch 11 8 6 = [] := by
    rfl
  have h_7 : degreeTwelveModelBTopThirdPairedBranch 11 8 7 = [] := by
    rfl
  have h_9 : degreeTwelveModelBTopThirdPairedBranch 11 8 9 = [] := by
    rfl
  have h_10 : degreeTwelveModelBTopThirdPairedBranch 11 8 10 = [] := by
    rfl
  rw [degreeTwelve_modelB_topThird_cover 11 8 (by rfl) (by rfl),
    degreeTwelve_modelB_topThirdFixed_empty_data_11_8,
    List.nil_append,
    degreeTwelve_modelB_topThirdSuffix_cons 11 8 3 0 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 8 4 1 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 8 5 2 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 8 6 3 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 8 7 4 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 8 9 5 (by rfl),
    degreeTwelve_modelB_topThirdSuffix_cons 11 8 10 6 (by rfl),
    degreeTwelve_modelB_topThirdPaired_data_11_8_3,
    degreeTwelve_modelB_topThirdPaired_data_11_8_4,
    degreeTwelve_modelB_topThirdPaired_data_11_8_5,
    h_6,
    h_7,
    h_9,
    h_10,
    degreeTwelve_modelB_topThirdSuffix_empty 11 8 7 (by rfl)]
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_11_9 :
    degreeTwelveModelBTopSecondPairedBranch 11 9 = [
      degreeTwelveModelBFrontierState450,
      degreeTwelveModelBFrontierState451,
      degreeTwelveModelBFrontierState452,
      degreeTwelveModelBFrontierState453,
      degreeTwelveModelBFrontierState454,
      degreeTwelveModelBFrontierState455,
      degreeTwelveModelBFrontierState456,
      degreeTwelveModelBFrontierState457,
      degreeTwelveModelBFrontierState458,
      degreeTwelveModelBFrontierState459
    ] := by
  rfl

theorem degreeTwelve_modelB_topSecondPaired_data_11_10 :
    degreeTwelveModelBTopSecondPairedBranch 11 10 = [] := by
  rfl

def degreeTwelveModelBFrontierBlock00 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelBFrontierState000,
    degreeTwelveModelBFrontierState001,
    degreeTwelveModelBFrontierState002,
    degreeTwelveModelBFrontierState003,
    degreeTwelveModelBFrontierState004,
    degreeTwelveModelBFrontierState005,
    degreeTwelveModelBFrontierState006,
    degreeTwelveModelBFrontierState007,
    degreeTwelveModelBFrontierState008,
    degreeTwelveModelBFrontierState009,
    degreeTwelveModelBFrontierState010,
    degreeTwelveModelBFrontierState011,
    degreeTwelveModelBFrontierState012,
    degreeTwelveModelBFrontierState013,
    degreeTwelveModelBFrontierState014,
    degreeTwelveModelBFrontierState015
  ]

theorem degreeTwelve_modelB_frontierBlock_data_0 :
    involutionFrontierStateBlock 12 16 0 model12B.x = degreeTwelveModelBFrontierBlock00 := by rfl

def degreeTwelveModelBFrontierBlock01 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelBFrontierState016,
    degreeTwelveModelBFrontierState017,
    degreeTwelveModelBFrontierState018,
    degreeTwelveModelBFrontierState019,
    degreeTwelveModelBFrontierState020,
    degreeTwelveModelBFrontierState021,
    degreeTwelveModelBFrontierState022,
    degreeTwelveModelBFrontierState023,
    degreeTwelveModelBFrontierState024,
    degreeTwelveModelBFrontierState025,
    degreeTwelveModelBFrontierState026,
    degreeTwelveModelBFrontierState027,
    degreeTwelveModelBFrontierState028,
    degreeTwelveModelBFrontierState029,
    degreeTwelveModelBFrontierState030,
    degreeTwelveModelBFrontierState031
  ]

theorem degreeTwelve_modelB_frontierBlock_data_1 :
    involutionFrontierStateBlock 12 16 1 model12B.x = degreeTwelveModelBFrontierBlock01 := by rfl

def degreeTwelveModelBFrontierBlock02 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelBFrontierState032,
    degreeTwelveModelBFrontierState033,
    degreeTwelveModelBFrontierState034,
    degreeTwelveModelBFrontierState035,
    degreeTwelveModelBFrontierState036,
    degreeTwelveModelBFrontierState037,
    degreeTwelveModelBFrontierState038,
    degreeTwelveModelBFrontierState039,
    degreeTwelveModelBFrontierState040,
    degreeTwelveModelBFrontierState041,
    degreeTwelveModelBFrontierState042,
    degreeTwelveModelBFrontierState043,
    degreeTwelveModelBFrontierState044,
    degreeTwelveModelBFrontierState045,
    degreeTwelveModelBFrontierState046,
    degreeTwelveModelBFrontierState047
  ]

theorem degreeTwelve_modelB_frontierBlock_data_2 :
    involutionFrontierStateBlock 12 16 2 model12B.x = degreeTwelveModelBFrontierBlock02 := by rfl

def degreeTwelveModelBFrontierBlock03 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelBFrontierState048,
    degreeTwelveModelBFrontierState049,
    degreeTwelveModelBFrontierState050,
    degreeTwelveModelBFrontierState051,
    degreeTwelveModelBFrontierState052,
    degreeTwelveModelBFrontierState053,
    degreeTwelveModelBFrontierState054,
    degreeTwelveModelBFrontierState055,
    degreeTwelveModelBFrontierState056,
    degreeTwelveModelBFrontierState057,
    degreeTwelveModelBFrontierState058,
    degreeTwelveModelBFrontierState059,
    degreeTwelveModelBFrontierState060,
    degreeTwelveModelBFrontierState061,
    degreeTwelveModelBFrontierState062,
    degreeTwelveModelBFrontierState063
  ]

theorem degreeTwelve_modelB_frontierBlock_data_3 :
    involutionFrontierStateBlock 12 16 3 model12B.x = degreeTwelveModelBFrontierBlock03 := by rfl

def degreeTwelveModelBFrontierBlock04 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelBFrontierState064,
    degreeTwelveModelBFrontierState065,
    degreeTwelveModelBFrontierState066,
    degreeTwelveModelBFrontierState067,
    degreeTwelveModelBFrontierState068,
    degreeTwelveModelBFrontierState069,
    degreeTwelveModelBFrontierState070,
    degreeTwelveModelBFrontierState071,
    degreeTwelveModelBFrontierState072,
    degreeTwelveModelBFrontierState073,
    degreeTwelveModelBFrontierState074,
    degreeTwelveModelBFrontierState075,
    degreeTwelveModelBFrontierState076,
    degreeTwelveModelBFrontierState077,
    degreeTwelveModelBFrontierState078,
    degreeTwelveModelBFrontierState079
  ]

theorem degreeTwelve_modelB_frontierBlock_data_4 :
    involutionFrontierStateBlock 12 16 4 model12B.x = degreeTwelveModelBFrontierBlock04 := by rfl

def degreeTwelveModelBFrontierBlock05 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelBFrontierState080,
    degreeTwelveModelBFrontierState081,
    degreeTwelveModelBFrontierState082,
    degreeTwelveModelBFrontierState083,
    degreeTwelveModelBFrontierState084,
    degreeTwelveModelBFrontierState085,
    degreeTwelveModelBFrontierState086,
    degreeTwelveModelBFrontierState087,
    degreeTwelveModelBFrontierState088,
    degreeTwelveModelBFrontierState089,
    degreeTwelveModelBFrontierState090,
    degreeTwelveModelBFrontierState091,
    degreeTwelveModelBFrontierState092,
    degreeTwelveModelBFrontierState093,
    degreeTwelveModelBFrontierState094,
    degreeTwelveModelBFrontierState095
  ]

theorem degreeTwelve_modelB_frontierBlock_data_5 :
    involutionFrontierStateBlock 12 16 5 model12B.x = degreeTwelveModelBFrontierBlock05 := by rfl

def degreeTwelveModelBFrontierBlock06 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelBFrontierState096,
    degreeTwelveModelBFrontierState097,
    degreeTwelveModelBFrontierState098,
    degreeTwelveModelBFrontierState099,
    degreeTwelveModelBFrontierState100,
    degreeTwelveModelBFrontierState101,
    degreeTwelveModelBFrontierState102,
    degreeTwelveModelBFrontierState103,
    degreeTwelveModelBFrontierState104,
    degreeTwelveModelBFrontierState105,
    degreeTwelveModelBFrontierState106,
    degreeTwelveModelBFrontierState107,
    degreeTwelveModelBFrontierState108,
    degreeTwelveModelBFrontierState109,
    degreeTwelveModelBFrontierState110,
    degreeTwelveModelBFrontierState111
  ]

theorem degreeTwelve_modelB_frontierBlock_data_6 :
    involutionFrontierStateBlock 12 16 6 model12B.x = degreeTwelveModelBFrontierBlock06 := by
  change ((compatibleInvolutionFrontierStates 12 model12B.x).drop 96).take 16 = _
  rw [show 96 = 88 + 8 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_drop_88_checkpoint]
  rfl

def degreeTwelveModelBFrontierBlock07 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelBFrontierState112,
    degreeTwelveModelBFrontierState113,
    degreeTwelveModelBFrontierState114,
    degreeTwelveModelBFrontierState115,
    degreeTwelveModelBFrontierState116,
    degreeTwelveModelBFrontierState117,
    degreeTwelveModelBFrontierState118,
    degreeTwelveModelBFrontierState119,
    degreeTwelveModelBFrontierState120,
    degreeTwelveModelBFrontierState121,
    degreeTwelveModelBFrontierState122,
    degreeTwelveModelBFrontierState123,
    degreeTwelveModelBFrontierState124,
    degreeTwelveModelBFrontierState125,
    degreeTwelveModelBFrontierState126,
    degreeTwelveModelBFrontierState127
  ]

theorem degreeTwelve_modelB_frontierBlock_data_7 :
    involutionFrontierStateBlock 12 16 7 model12B.x = degreeTwelveModelBFrontierBlock07 := by
  change ((compatibleInvolutionFrontierStates 12 model12B.x).drop 112).take 16 = _
  rw [show 112 = 108 + 4 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_drop_108_checkpoint]
  rfl

def degreeTwelveModelBFrontierBlock08 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelBFrontierState128,
    degreeTwelveModelBFrontierState129,
    degreeTwelveModelBFrontierState130,
    degreeTwelveModelBFrontierState131,
    degreeTwelveModelBFrontierState132,
    degreeTwelveModelBFrontierState133,
    degreeTwelveModelBFrontierState134,
    degreeTwelveModelBFrontierState135,
    degreeTwelveModelBFrontierState136,
    degreeTwelveModelBFrontierState137,
    degreeTwelveModelBFrontierState138,
    degreeTwelveModelBFrontierState139,
    degreeTwelveModelBFrontierState140,
    degreeTwelveModelBFrontierState141,
    degreeTwelveModelBFrontierState142,
    degreeTwelveModelBFrontierState143
  ]

theorem degreeTwelve_modelB_frontierBlock_data_8 :
    involutionFrontierStateBlock 12 16 8 model12B.x = degreeTwelveModelBFrontierBlock08 := by
  change ((compatibleInvolutionFrontierStates 12 model12B.x).drop 128).take 16 = _
  rw [show 128 = 128 + 0 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_3_1]
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_3_1,
    degreeTwelve_modelB_topSecondSuffix_cons_3_2,
    degreeTwelve_modelB_topSecondSuffix_cons_3_3,
    degreeTwelve_modelB_topSecondSuffix_cons_3_4,
    degreeTwelve_modelB_topSecondPaired_data_3_4,
    degreeTwelve_modelB_topSecondPaired_data_3_5,
    degreeTwelve_modelB_topSecondPaired_data_3_6,
    degreeTwelve_modelB_topSecondPaired_data_3_7]
  rfl

def degreeTwelveModelBFrontierBlock09 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelBFrontierState144,
    degreeTwelveModelBFrontierState145,
    degreeTwelveModelBFrontierState146,
    degreeTwelveModelBFrontierState147,
    degreeTwelveModelBFrontierState148,
    degreeTwelveModelBFrontierState149,
    degreeTwelveModelBFrontierState150,
    degreeTwelveModelBFrontierState151,
    degreeTwelveModelBFrontierState152,
    degreeTwelveModelBFrontierState153,
    degreeTwelveModelBFrontierState154,
    degreeTwelveModelBFrontierState155,
    degreeTwelveModelBFrontierState156,
    degreeTwelveModelBFrontierState157,
    degreeTwelveModelBFrontierState158,
    degreeTwelveModelBFrontierState159
  ]

theorem degreeTwelve_modelB_frontierBlock_data_9 :
    involutionFrontierStateBlock 12 16 9 model12B.x = degreeTwelveModelBFrontierBlock09 := by
  change ((compatibleInvolutionFrontierStates 12 model12B.x).drop 144).take 16 = _
  rw [show 144 = 144 + 0 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_3_5]
  unfold degreeTwelveModelBTopSecondCheckpoint
  change List.take 16 (List.drop 0
    (degreeTwelveModelBTopSecondPairedSuffix 3 5 ++
      degreeTwelveModelBPairedRootSuffix 3)) = _
  rw [degreeTwelve_modelB_topSecondSuffix_cons_3_5,
    degreeTwelve_modelB_topSecondSuffix_cons_3_6,
    degreeTwelve_modelB_topSecondSuffix_cons_3_7,
    degreeTwelve_modelB_topSecondSuffix_cons_3_8,
    degreeTwelve_modelB_topSecondPaired_data_3_8,
    degreeTwelve_modelB_topSecondPaired_data_3_9,
    degreeTwelve_modelB_topSecondPaired_data_3_10,
    degreeTwelve_modelB_topSecondPaired_data_3_11,
    degreeTwelve_modelB_pairedRootSuffix_cons_3,
    degreeTwelve_modelB_topSecond_cover 4 (by rfl) (by rfl),
    degreeTwelve_modelB_topSecondFixed_data_4]
  rfl

def degreeTwelveModelBFrontierBlock10 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelBFrontierState160,
    degreeTwelveModelBFrontierState161,
    degreeTwelveModelBFrontierState162,
    degreeTwelveModelBFrontierState163,
    degreeTwelveModelBFrontierState164,
    degreeTwelveModelBFrontierState165,
    degreeTwelveModelBFrontierState166,
    degreeTwelveModelBFrontierState167,
    degreeTwelveModelBFrontierState168,
    degreeTwelveModelBFrontierState169,
    degreeTwelveModelBFrontierState170,
    degreeTwelveModelBFrontierState171,
    degreeTwelveModelBFrontierState172,
    degreeTwelveModelBFrontierState173,
    degreeTwelveModelBFrontierState174,
    degreeTwelveModelBFrontierState175
  ]

theorem degreeTwelve_modelB_frontierBlock_data_10 :
    involutionFrontierStateBlock 12 16 10 model12B.x = degreeTwelveModelBFrontierBlock10 := by
  change ((compatibleInvolutionFrontierStates 12 model12B.x).drop 160).take 16 = _
  rw [show 160 = 156 + 4 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_3_9]
  rfl

def degreeTwelveModelBFrontierBlock11 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelBFrontierState176,
    degreeTwelveModelBFrontierState177,
    degreeTwelveModelBFrontierState178,
    degreeTwelveModelBFrontierState179,
    degreeTwelveModelBFrontierState180,
    degreeTwelveModelBFrontierState181,
    degreeTwelveModelBFrontierState182,
    degreeTwelveModelBFrontierState183,
    degreeTwelveModelBFrontierState184,
    degreeTwelveModelBFrontierState185,
    degreeTwelveModelBFrontierState186,
    degreeTwelveModelBFrontierState187,
    degreeTwelveModelBFrontierState188,
    degreeTwelveModelBFrontierState189,
    degreeTwelveModelBFrontierState190,
    degreeTwelveModelBFrontierState191
  ]

theorem degreeTwelve_modelB_frontierBlock_data_11 :
    involutionFrontierStateBlock 12 16 11 model12B.x = degreeTwelveModelBFrontierBlock11 := by
  change ((compatibleInvolutionFrontierStates 12 model12B.x).drop 176).take 16 = _
  rw [show 176 = 176 + 0 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_4_3]
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_4_3,
    degreeTwelve_modelB_topSecondSuffix_cons_4_4,
    degreeTwelve_modelB_topSecondSuffix_cons_4_5,
    degreeTwelve_modelB_topSecondSuffix_cons_4_6,
    degreeTwelve_modelB_topSecondSuffix_cons_4_7,
    degreeTwelve_modelB_topSecondSuffix_cons_4_8,
    degreeTwelve_modelB_topSecondPaired_data_4_6,
    degreeTwelve_modelB_topSecondPaired_data_4_7,
    degreeTwelve_modelB_topSecondPaired_data_4_8,
    degreeTwelve_modelB_topSecondPaired_data_4_9,
    degreeTwelve_modelB_topSecondPaired_data_4_10,
    degreeTwelve_modelB_topSecondPaired_data_4_11]
  rfl

def degreeTwelveModelBFrontierBlock12 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelBFrontierState192,
    degreeTwelveModelBFrontierState193,
    degreeTwelveModelBFrontierState194,
    degreeTwelveModelBFrontierState195,
    degreeTwelveModelBFrontierState196,
    degreeTwelveModelBFrontierState197,
    degreeTwelveModelBFrontierState198,
    degreeTwelveModelBFrontierState199,
    degreeTwelveModelBFrontierState200,
    degreeTwelveModelBFrontierState201,
    degreeTwelveModelBFrontierState202,
    degreeTwelveModelBFrontierState203,
    degreeTwelveModelBFrontierState204,
    degreeTwelveModelBFrontierState205,
    degreeTwelveModelBFrontierState206,
    degreeTwelveModelBFrontierState207
  ]

theorem degreeTwelve_modelB_frontierBlock_data_12 :
    involutionFrontierStateBlock 12 16 12 model12B.x = degreeTwelveModelBFrontierBlock12 := by
  change ((compatibleInvolutionFrontierStates 12 model12B.x).drop 192).take 16 = _
  rw [show 192 = 191 + 1 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_4_8]
  unfold degreeTwelveModelBTopSecondCheckpoint
  change List.take 16 (List.drop 1
    (degreeTwelveModelBTopSecondPairedSuffix 4 8 ++
      degreeTwelveModelBPairedRootSuffix 4)) = _
  rw [degreeTwelve_modelB_topSecondSuffix_cons_4_8,
    degreeTwelve_modelB_topSecondPaired_data_4_11,
    degreeTwelve_modelB_pairedRootSuffix_cons_4,
    degreeTwelve_modelB_topSecond_cover 5 (by rfl) (by rfl),
    degreeTwelve_modelB_topSecondFixed_data_5,
    degreeTwelve_modelB_topSecondSuffix_cons_5_0,
    degreeTwelve_modelB_topSecondSuffix_cons_5_1,
    degreeTwelve_modelB_topSecondPaired_data_5_2,
    degreeTwelve_modelB_topSecondPaired_data_5_3]
  rfl

def degreeTwelveModelBFrontierBlock13 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelBFrontierState208,
    degreeTwelveModelBFrontierState209,
    degreeTwelveModelBFrontierState210,
    degreeTwelveModelBFrontierState211,
    degreeTwelveModelBFrontierState212,
    degreeTwelveModelBFrontierState213,
    degreeTwelveModelBFrontierState214,
    degreeTwelveModelBFrontierState215,
    degreeTwelveModelBFrontierState216,
    degreeTwelveModelBFrontierState217,
    degreeTwelveModelBFrontierState218,
    degreeTwelveModelBFrontierState219,
    degreeTwelveModelBFrontierState220,
    degreeTwelveModelBFrontierState221,
    degreeTwelveModelBFrontierState222,
    degreeTwelveModelBFrontierState223
  ]

theorem degreeTwelve_modelB_frontierBlock_data_13 :
    involutionFrontierStateBlock 12 16 13 model12B.x = degreeTwelveModelBFrontierBlock13 := by
  change ((compatibleInvolutionFrontierStates 12 model12B.x).drop 208).take 16 = _
  rw [show 208 = 204 + 4 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_5_1]
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_5_1,
    degreeTwelve_modelB_topSecondSuffix_cons_5_2,
    degreeTwelve_modelB_topSecondSuffix_cons_5_3,
    degreeTwelve_modelB_topSecondSuffix_cons_5_4,
    degreeTwelve_modelB_topSecondSuffix_cons_5_5,
    degreeTwelve_modelB_topSecondSuffix_cons_5_6,
    degreeTwelve_modelB_topSecondPaired_data_5_3,
    degreeTwelve_modelB_topSecondPaired_data_5_4,
    degreeTwelve_modelB_topSecondPaired_data_5_6,
    degreeTwelve_modelB_topSecondPaired_data_5_7,
    degreeTwelve_modelB_topSecondPaired_data_5_8,
    degreeTwelve_modelB_topSecondPaired_data_5_9]
  rfl

def degreeTwelveModelBFrontierBlock14 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelBFrontierState224,
    degreeTwelveModelBFrontierState225,
    degreeTwelveModelBFrontierState226,
    degreeTwelveModelBFrontierState227,
    degreeTwelveModelBFrontierState228,
    degreeTwelveModelBFrontierState229,
    degreeTwelveModelBFrontierState230,
    degreeTwelveModelBFrontierState231,
    degreeTwelveModelBFrontierState232,
    degreeTwelveModelBFrontierState233,
    degreeTwelveModelBFrontierState234,
    degreeTwelveModelBFrontierState235,
    degreeTwelveModelBFrontierState236,
    degreeTwelveModelBFrontierState237,
    degreeTwelveModelBFrontierState238,
    degreeTwelveModelBFrontierState239
  ]

theorem degreeTwelve_modelB_frontierBlock_data_14 :
    involutionFrontierStateBlock 12 16 14 model12B.x = degreeTwelveModelBFrontierBlock14 := by
  change ((compatibleInvolutionFrontierStates 12 model12B.x).drop 224).take 16 = _
  rw [show 224 = 223 + 1 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_5_6]
  unfold degreeTwelveModelBTopSecondCheckpoint
  change List.take 16 (List.drop 1
    (degreeTwelveModelBTopSecondPairedSuffix 5 6 ++
      degreeTwelveModelBPairedRootSuffix 5)) = _
  rw [degreeTwelve_modelB_topSecondSuffix_cons_5_6,
    degreeTwelve_modelB_topSecondSuffix_cons_5_7,
    degreeTwelve_modelB_topSecondSuffix_cons_5_8,
    degreeTwelve_modelB_topSecondPaired_data_5_9,
    degreeTwelve_modelB_topSecondPaired_data_5_10,
    degreeTwelve_modelB_topSecondPaired_data_5_11,
    degreeTwelve_modelB_pairedRootSuffix_cons_5,
    degreeTwelve_modelB_topSecond_cover 6 (by rfl) (by rfl),
    degreeTwelve_modelB_topSecondFixed_data_6]
  rfl

def degreeTwelveModelBFrontierBlock15 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelBFrontierState240,
    degreeTwelveModelBFrontierState241,
    degreeTwelveModelBFrontierState242,
    degreeTwelveModelBFrontierState243,
    degreeTwelveModelBFrontierState244,
    degreeTwelveModelBFrontierState245,
    degreeTwelveModelBFrontierState246,
    degreeTwelveModelBFrontierState247,
    degreeTwelveModelBFrontierState248,
    degreeTwelveModelBFrontierState249,
    degreeTwelveModelBFrontierState250,
    degreeTwelveModelBFrontierState251,
    degreeTwelveModelBFrontierState252,
    degreeTwelveModelBFrontierState253,
    degreeTwelveModelBFrontierState254,
    degreeTwelveModelBFrontierState255
  ]

theorem degreeTwelve_modelB_frontierBlock_data_15 :
    involutionFrontierStateBlock 12 16 15 model12B.x = degreeTwelveModelBFrontierBlock15 := by
  change ((compatibleInvolutionFrontierStates 12 model12B.x).drop 240).take 16 = _
  rw [show 240 = 232 + 8 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_5_9]
  rfl

def degreeTwelveModelBFrontierBlock16 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelBFrontierState256,
    degreeTwelveModelBFrontierState257,
    degreeTwelveModelBFrontierState258,
    degreeTwelveModelBFrontierState259,
    degreeTwelveModelBFrontierState260,
    degreeTwelveModelBFrontierState261,
    degreeTwelveModelBFrontierState262,
    degreeTwelveModelBFrontierState263,
    degreeTwelveModelBFrontierState264,
    degreeTwelveModelBFrontierState265,
    degreeTwelveModelBFrontierState266,
    degreeTwelveModelBFrontierState267,
    degreeTwelveModelBFrontierState268,
    degreeTwelveModelBFrontierState269,
    degreeTwelveModelBFrontierState270,
    degreeTwelveModelBFrontierState271
  ]

theorem degreeTwelve_modelB_frontierBlock_data_16 :
    involutionFrontierStateBlock 12 16 16 model12B.x = degreeTwelveModelBFrontierBlock16 := by
  change ((compatibleInvolutionFrontierStates 12 model12B.x).drop 256).take 16 = _
  rw [show 256 = 251 + 5 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_6_4]
  unfold degreeTwelveModelBTopSecondCheckpoint
  change List.take 16 (List.drop 5
    (degreeTwelveModelBTopSecondPairedSuffix 6 4 ++
      degreeTwelveModelBPairedRootSuffix 6)) = _
  rw [degreeTwelve_modelB_topSecondSuffix_cons_6_4,
    degreeTwelve_modelB_topSecondSuffix_cons_6_5,
    degreeTwelve_modelB_topSecondSuffix_cons_6_6,
    degreeTwelve_modelB_topSecondSuffix_cons_6_7,
    degreeTwelve_modelB_topSecondSuffix_cons_6_8,
    degreeTwelve_modelB_topSecondPaired_data_6_7,
    degreeTwelve_modelB_topSecondPaired_data_6_8,
    degreeTwelve_modelB_topSecondPaired_data_6_9,
    degreeTwelve_modelB_topSecondPaired_data_6_10,
    degreeTwelve_modelB_topSecondPaired_data_6_11,
    degreeTwelve_modelB_pairedRootSuffix_cons_6,
    degreeTwelve_modelB_topSecond_cover 7 (by rfl) (by rfl),
    degreeTwelve_modelB_topSecondFixed_data_7]
  rfl

def degreeTwelveModelBFrontierBlock17 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelBFrontierState272,
    degreeTwelveModelBFrontierState273,
    degreeTwelveModelBFrontierState274,
    degreeTwelveModelBFrontierState275,
    degreeTwelveModelBFrontierState276,
    degreeTwelveModelBFrontierState277,
    degreeTwelveModelBFrontierState278,
    degreeTwelveModelBFrontierState279,
    degreeTwelveModelBFrontierState280,
    degreeTwelveModelBFrontierState281,
    degreeTwelveModelBFrontierState282,
    degreeTwelveModelBFrontierState283,
    degreeTwelveModelBFrontierState284,
    degreeTwelveModelBFrontierState285,
    degreeTwelveModelBFrontierState286,
    degreeTwelveModelBFrontierState287
  ]

theorem degreeTwelve_modelB_frontierBlock_data_17 :
    involutionFrontierStateBlock 12 16 17 model12B.x = degreeTwelveModelBFrontierBlock17 := by
  change ((compatibleInvolutionFrontierStates 12 model12B.x).drop 272).take 16 = _
  rw [show 272 = 270 + 2 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_6_9]
  unfold degreeTwelveModelBTopSecondCheckpoint
  change List.take 16 (List.drop 2
    (degreeTwelveModelBTopSecondPairedSuffix 6 9 ++
      degreeTwelveModelBPairedRootSuffix 6)) = _
  rw [degreeTwelve_modelB_pairedRootSuffix_cons_6,
    degreeTwelve_modelB_topSecond_cover 7 (by rfl) (by rfl),
    degreeTwelve_modelB_topSecondFixed_data_7,
    degreeTwelve_modelB_topSecondSuffix_cons_7_0,
    degreeTwelve_modelB_topSecondSuffix_cons_7_1,
    degreeTwelve_modelB_topSecondSuffix_cons_7_2,
    degreeTwelve_modelB_topSecondSuffix_cons_7_3,
    degreeTwelve_modelB_topSecondPaired_data_7_2,
    degreeTwelve_modelB_topSecondPaired_data_7_3,
    degreeTwelve_modelB_topSecondPaired_data_7_4,
    degreeTwelve_modelB_topSecondPaired_data_7_5]
  rfl

def degreeTwelveModelBFrontierBlock18 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelBFrontierState288,
    degreeTwelveModelBFrontierState289,
    degreeTwelveModelBFrontierState290,
    degreeTwelveModelBFrontierState291,
    degreeTwelveModelBFrontierState292,
    degreeTwelveModelBFrontierState293,
    degreeTwelveModelBFrontierState294,
    degreeTwelveModelBFrontierState295,
    degreeTwelveModelBFrontierState296,
    degreeTwelveModelBFrontierState297,
    degreeTwelveModelBFrontierState298,
    degreeTwelveModelBFrontierState299,
    degreeTwelveModelBFrontierState300,
    degreeTwelveModelBFrontierState301,
    degreeTwelveModelBFrontierState302,
    degreeTwelveModelBFrontierState303
  ]

theorem degreeTwelve_modelB_frontierBlock_data_18 :
    involutionFrontierStateBlock 12 16 18 model12B.x = degreeTwelveModelBFrontierBlock18 := by
  change ((compatibleInvolutionFrontierStates 12 model12B.x).drop 288).take 16 = _
  rw [show 288 = 286 + 2 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_7_3]
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_7_3,
    degreeTwelve_modelB_topSecondSuffix_cons_7_4,
    degreeTwelve_modelB_topSecondSuffix_cons_7_5,
    degreeTwelve_modelB_topSecondSuffix_cons_7_6,
    degreeTwelve_modelB_topSecondSuffix_cons_7_7,
    degreeTwelve_modelB_topSecondPaired_data_7_5,
    degreeTwelve_modelB_topSecondPaired_data_7_6,
    degreeTwelve_modelB_topSecondPaired_data_7_8,
    degreeTwelve_modelB_topSecondPaired_data_7_9,
    degreeTwelve_modelB_topSecondPaired_data_7_10]
  rfl

def degreeTwelveModelBFrontierBlock19 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelBFrontierState304,
    degreeTwelveModelBFrontierState305,
    degreeTwelveModelBFrontierState306,
    degreeTwelveModelBFrontierState307,
    degreeTwelveModelBFrontierState308,
    degreeTwelveModelBFrontierState309,
    degreeTwelveModelBFrontierState310,
    degreeTwelveModelBFrontierState311,
    degreeTwelveModelBFrontierState312,
    degreeTwelveModelBFrontierState313,
    degreeTwelveModelBFrontierState314,
    degreeTwelveModelBFrontierState315,
    degreeTwelveModelBFrontierState316,
    degreeTwelveModelBFrontierState317,
    degreeTwelveModelBFrontierState318,
    degreeTwelveModelBFrontierState319
  ]

theorem degreeTwelve_modelB_frontierBlock_data_19 :
    involutionFrontierStateBlock 12 16 19 model12B.x = degreeTwelveModelBFrontierBlock19 := by
  change ((compatibleInvolutionFrontierStates 12 model12B.x).drop 304).take 16 = _
  rw [show 304 = 302 + 2 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_7_7]
  unfold degreeTwelveModelBTopSecondCheckpoint
  change List.take 16 (List.drop 2
    (degreeTwelveModelBTopSecondPairedSuffix 7 7 ++
      degreeTwelveModelBPairedRootSuffix 7)) = _
  rw [degreeTwelve_modelB_topSecondSuffix_cons_7_7,
    degreeTwelve_modelB_topSecondSuffix_cons_7_8,
    degreeTwelve_modelB_topSecondPaired_data_7_10,
    degreeTwelve_modelB_topSecondPaired_data_7_11,
    degreeTwelve_modelB_pairedRootSuffix_cons_7,
    degreeTwelve_modelB_topSecond_cover 8 (by rfl) (by rfl),
    degreeTwelve_modelB_topSecondFixed_data_8,
    degreeTwelve_modelB_topSecondSuffix_cons_8_0,
    degreeTwelve_modelB_topSecondSuffix_cons_8_1,
    degreeTwelve_modelB_topSecondPaired_data_8_2,
    degreeTwelve_modelB_topSecondPaired_data_8_3]
  rfl

def degreeTwelveModelBFrontierBlock20 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelBFrontierState320,
    degreeTwelveModelBFrontierState321,
    degreeTwelveModelBFrontierState322,
    degreeTwelveModelBFrontierState323,
    degreeTwelveModelBFrontierState324,
    degreeTwelveModelBFrontierState325,
    degreeTwelveModelBFrontierState326,
    degreeTwelveModelBFrontierState327,
    degreeTwelveModelBFrontierState328,
    degreeTwelveModelBFrontierState329,
    degreeTwelveModelBFrontierState330,
    degreeTwelveModelBFrontierState331,
    degreeTwelveModelBFrontierState332,
    degreeTwelveModelBFrontierState333,
    degreeTwelveModelBFrontierState334,
    degreeTwelveModelBFrontierState335
  ]

theorem degreeTwelve_modelB_frontierBlock_data_20 :
    involutionFrontierStateBlock 12 16 20 model12B.x = degreeTwelveModelBFrontierBlock20 := by
  change ((compatibleInvolutionFrontierStates 12 model12B.x).drop 320).take 16 = _
  rw [show 320 = 318 + 2 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_8_1]
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_8_1,
    degreeTwelve_modelB_topSecondSuffix_cons_8_2,
    degreeTwelve_modelB_topSecondSuffix_cons_8_3,
    degreeTwelve_modelB_topSecondSuffix_cons_8_4,
    degreeTwelve_modelB_topSecondPaired_data_8_3,
    degreeTwelve_modelB_topSecondPaired_data_8_4,
    degreeTwelve_modelB_topSecondPaired_data_8_5,
    degreeTwelve_modelB_topSecondPaired_data_8_6]
  rfl

def degreeTwelveModelBFrontierBlock21 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelBFrontierState336,
    degreeTwelveModelBFrontierState337,
    degreeTwelveModelBFrontierState338,
    degreeTwelveModelBFrontierState339,
    degreeTwelveModelBFrontierState340,
    degreeTwelveModelBFrontierState341,
    degreeTwelveModelBFrontierState342,
    degreeTwelveModelBFrontierState343,
    degreeTwelveModelBFrontierState344,
    degreeTwelveModelBFrontierState345,
    degreeTwelveModelBFrontierState346,
    degreeTwelveModelBFrontierState347,
    degreeTwelveModelBFrontierState348,
    degreeTwelveModelBFrontierState349,
    degreeTwelveModelBFrontierState350,
    degreeTwelveModelBFrontierState351
  ]

theorem degreeTwelve_modelB_frontierBlock_data_21 :
    involutionFrontierStateBlock 12 16 21 model12B.x = degreeTwelveModelBFrontierBlock21 := by
  change ((compatibleInvolutionFrontierStates 12 model12B.x).drop 336).take 16 = _
  rw [show 336 = 327 + 9 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_8_4]
  rfl

def degreeTwelveModelBFrontierBlock22 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelBFrontierState352,
    degreeTwelveModelBFrontierState353,
    degreeTwelveModelBFrontierState354,
    degreeTwelveModelBFrontierState355,
    degreeTwelveModelBFrontierState356,
    degreeTwelveModelBFrontierState357,
    degreeTwelveModelBFrontierState358,
    degreeTwelveModelBFrontierState359,
    degreeTwelveModelBFrontierState360,
    degreeTwelveModelBFrontierState361,
    degreeTwelveModelBFrontierState362,
    degreeTwelveModelBFrontierState363,
    degreeTwelveModelBFrontierState364,
    degreeTwelveModelBFrontierState365,
    degreeTwelveModelBFrontierState366,
    degreeTwelveModelBFrontierState367
  ]

theorem degreeTwelve_modelB_frontierBlock_data_22 :
    involutionFrontierStateBlock 12 16 22 model12B.x = degreeTwelveModelBFrontierBlock22 := by
  change ((compatibleInvolutionFrontierStates 12 model12B.x).drop 352).take 16 = _
  rw [show 352 = 346 + 6 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_8_9]
  unfold degreeTwelveModelBTopSecondCheckpoint
  change List.take 16 (List.drop 6
    (degreeTwelveModelBTopSecondPairedSuffix 8 9 ++
      degreeTwelveModelBPairedRootSuffix 8)) = _
  rw [degreeTwelve_modelB_pairedRootSuffix_cons_8,
    degreeTwelve_modelB_topSecond_cover 9 (by rfl) (by rfl),
    degreeTwelve_modelB_topSecondFixed_data_9,
    degreeTwelve_modelB_topSecondSuffix_cons_9_0,
    degreeTwelve_modelB_topSecondSuffix_cons_9_1,
    degreeTwelve_modelB_topSecondSuffix_cons_9_2,
    degreeTwelve_modelB_topSecondSuffix_cons_9_3,
    degreeTwelve_modelB_topSecondSuffix_cons_9_4,
    degreeTwelve_modelB_topSecondPaired_data_9_2,
    degreeTwelve_modelB_topSecondPaired_data_9_3,
    degreeTwelve_modelB_topSecondPaired_data_9_4,
    degreeTwelve_modelB_topSecondPaired_data_9_5,
    degreeTwelve_modelB_topSecondPaired_data_9_6]
  rfl

def degreeTwelveModelBFrontierBlock23 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelBFrontierState368,
    degreeTwelveModelBFrontierState369,
    degreeTwelveModelBFrontierState370,
    degreeTwelveModelBFrontierState371,
    degreeTwelveModelBFrontierState372,
    degreeTwelveModelBFrontierState373,
    degreeTwelveModelBFrontierState374,
    degreeTwelveModelBFrontierState375,
    degreeTwelveModelBFrontierState376,
    degreeTwelveModelBFrontierState377,
    degreeTwelveModelBFrontierState378,
    degreeTwelveModelBFrontierState379,
    degreeTwelveModelBFrontierState380,
    degreeTwelveModelBFrontierState381,
    degreeTwelveModelBFrontierState382,
    degreeTwelveModelBFrontierState383
  ]

theorem degreeTwelve_modelB_frontierBlock_data_23 :
    involutionFrontierStateBlock 12 16 23 model12B.x = degreeTwelveModelBFrontierBlock23 := by
  change ((compatibleInvolutionFrontierStates 12 model12B.x).drop 368).take 16 = _
  rw [show 368 = 368 + 0 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_9_5]
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_9_5,
    degreeTwelve_modelB_topSecondSuffix_cons_9_6,
    degreeTwelve_modelB_topSecondSuffix_cons_9_7,
    degreeTwelve_modelB_topSecondPaired_data_9_7,
    degreeTwelve_modelB_topSecondPaired_data_9_8,
    degreeTwelve_modelB_topSecondPaired_data_9_10]
  rfl

def degreeTwelveModelBFrontierBlock24 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelBFrontierState384,
    degreeTwelveModelBFrontierState385,
    degreeTwelveModelBFrontierState386,
    degreeTwelveModelBFrontierState387,
    degreeTwelveModelBFrontierState388,
    degreeTwelveModelBFrontierState389,
    degreeTwelveModelBFrontierState390,
    degreeTwelveModelBFrontierState391,
    degreeTwelveModelBFrontierState392,
    degreeTwelveModelBFrontierState393,
    degreeTwelveModelBFrontierState394,
    degreeTwelveModelBFrontierState395,
    degreeTwelveModelBFrontierState396,
    degreeTwelveModelBFrontierState397,
    degreeTwelveModelBFrontierState398,
    degreeTwelveModelBFrontierState399
  ]

theorem degreeTwelve_modelB_frontierBlock_data_24 :
    involutionFrontierStateBlock 12 16 24 model12B.x = degreeTwelveModelBFrontierBlock24 := by
  change ((compatibleInvolutionFrontierStates 12 model12B.x).drop 384).take 16 = _
  rw [show 384 = 384 + 0 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_9_9]
  unfold degreeTwelveModelBTopSecondCheckpoint
  change List.take 16 (List.drop 0
    (degreeTwelveModelBTopSecondPairedSuffix 9 9 ++
      degreeTwelveModelBPairedRootSuffix 9)) = _
  rw [degreeTwelve_modelB_pairedRootSuffix_cons_9,
    degreeTwelve_modelB_topSecond_cover 10 (by rfl) (by rfl),
    degreeTwelve_modelB_topSecondFixed_data_10,
    degreeTwelve_modelB_topSecondSuffix_cons_10_0,
    degreeTwelve_modelB_topSecondSuffix_cons_10_1,
    degreeTwelve_modelB_topSecondSuffix_cons_10_2,
    degreeTwelve_modelB_topSecondPaired_data_10_2,
    degreeTwelve_modelB_topSecondPaired_data_10_3,
    degreeTwelve_modelB_topSecondPaired_data_10_4]
  rfl

def degreeTwelveModelBFrontierBlock25 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelBFrontierState400,
    degreeTwelveModelBFrontierState401,
    degreeTwelveModelBFrontierState402,
    degreeTwelveModelBFrontierState403,
    degreeTwelveModelBFrontierState404,
    degreeTwelveModelBFrontierState405,
    degreeTwelveModelBFrontierState406,
    degreeTwelveModelBFrontierState407,
    degreeTwelveModelBFrontierState408,
    degreeTwelveModelBFrontierState409,
    degreeTwelveModelBFrontierState410,
    degreeTwelveModelBFrontierState411,
    degreeTwelveModelBFrontierState412,
    degreeTwelveModelBFrontierState413,
    degreeTwelveModelBFrontierState414,
    degreeTwelveModelBFrontierState415
  ]

theorem degreeTwelve_modelB_frontierBlock_data_25 :
    involutionFrontierStateBlock 12 16 25 model12B.x = degreeTwelveModelBFrontierBlock25 := by
  change ((compatibleInvolutionFrontierStates 12 model12B.x).drop 400).take 16 = _
  rw [show 400 = 400 + 0 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_10_3]
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_10_3,
    degreeTwelve_modelB_topSecondSuffix_cons_10_4,
    degreeTwelve_modelB_topSecondSuffix_cons_10_5,
    degreeTwelve_modelB_topSecondSuffix_cons_10_6,
    degreeTwelve_modelB_topSecondSuffix_cons_10_7,
    degreeTwelve_modelB_topSecondSuffix_cons_10_8,
    degreeTwelve_modelB_topSecondPaired_data_10_5,
    degreeTwelve_modelB_topSecondPaired_data_10_6,
    degreeTwelve_modelB_topSecondPaired_data_10_7,
    degreeTwelve_modelB_topSecondPaired_data_10_8,
    degreeTwelve_modelB_topSecondPaired_data_10_9,
    degreeTwelve_modelB_topSecondPaired_data_10_11]
  rfl

def degreeTwelveModelBFrontierBlock26 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelBFrontierState416,
    degreeTwelveModelBFrontierState417,
    degreeTwelveModelBFrontierState418,
    degreeTwelveModelBFrontierState419,
    degreeTwelveModelBFrontierState420,
    degreeTwelveModelBFrontierState421,
    degreeTwelveModelBFrontierState422,
    degreeTwelveModelBFrontierState423,
    degreeTwelveModelBFrontierState424,
    degreeTwelveModelBFrontierState425,
    degreeTwelveModelBFrontierState426,
    degreeTwelveModelBFrontierState427,
    degreeTwelveModelBFrontierState428,
    degreeTwelveModelBFrontierState429,
    degreeTwelveModelBFrontierState430,
    degreeTwelveModelBFrontierState431
  ]

theorem degreeTwelve_modelB_frontierBlock_data_26 :
    involutionFrontierStateBlock 12 16 26 model12B.x = degreeTwelveModelBFrontierBlock26 := by
  change ((compatibleInvolutionFrontierStates 12 model12B.x).drop 416).take 16 = _
  rw [show 416 = 412 + 4 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_10_8]
  rfl

def degreeTwelveModelBFrontierBlock27 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelBFrontierState432,
    degreeTwelveModelBFrontierState433,
    degreeTwelveModelBFrontierState434,
    degreeTwelveModelBFrontierState435,
    degreeTwelveModelBFrontierState436,
    degreeTwelveModelBFrontierState437,
    degreeTwelveModelBFrontierState438,
    degreeTwelveModelBFrontierState439,
    degreeTwelveModelBFrontierState440,
    degreeTwelveModelBFrontierState441,
    degreeTwelveModelBFrontierState442,
    degreeTwelveModelBFrontierState443,
    degreeTwelveModelBFrontierState444,
    degreeTwelveModelBFrontierState445,
    degreeTwelveModelBFrontierState446,
    degreeTwelveModelBFrontierState447
  ]

theorem degreeTwelve_modelB_frontierBlock_data_27 :
    involutionFrontierStateBlock 12 16 27 model12B.x = degreeTwelveModelBFrontierBlock27 := by
  change ((compatibleInvolutionFrontierStates 12 model12B.x).drop 432).take 16 = _
  rw [show 432 = 432 + 0 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_11_1]
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_11_1,
    degreeTwelve_modelB_topSecondSuffix_cons_11_2,
    degreeTwelve_modelB_topSecondSuffix_cons_11_3,
    degreeTwelve_modelB_topSecondSuffix_cons_11_4,
    degreeTwelve_modelB_topSecondSuffix_cons_11_5,
    degreeTwelve_modelB_topSecondSuffix_cons_11_6,
    degreeTwelve_modelB_topSecondPaired_data_11_3,
    degreeTwelve_modelB_topSecondPaired_data_11_4,
    degreeTwelve_modelB_topSecondPaired_data_11_5,
    degreeTwelve_modelB_topSecondPaired_data_11_6,
    degreeTwelve_modelB_topSecondPaired_data_11_7,
    degreeTwelve_modelB_topSecondPaired_data_11_8]
  rfl

def degreeTwelveModelBFrontierBlock28 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelBFrontierState448,
    degreeTwelveModelBFrontierState449,
    degreeTwelveModelBFrontierState450,
    degreeTwelveModelBFrontierState451,
    degreeTwelveModelBFrontierState452,
    degreeTwelveModelBFrontierState453,
    degreeTwelveModelBFrontierState454,
    degreeTwelveModelBFrontierState455,
    degreeTwelveModelBFrontierState456,
    degreeTwelveModelBFrontierState457,
    degreeTwelveModelBFrontierState458,
    degreeTwelveModelBFrontierState459
  ]

theorem degreeTwelve_modelB_frontierBlock_data_28 :
    involutionFrontierStateTail 12 16 28 model12B.x = degreeTwelveModelBFrontierBlock28 := by
  change (compatibleInvolutionFrontierStates 12 model12B.x).drop 448 = _
  rw [show 448 = 447 + 1 by omega, ← List.drop_drop,
    degreeTwelve_modelB_frontier_topSecondCheckpoint_11_6]
  unfold degreeTwelveModelBTopSecondCheckpoint
  rw [degreeTwelve_modelB_topSecondSuffix_cons_11_6,
    degreeTwelve_modelB_topSecondSuffix_cons_11_7,
    degreeTwelve_modelB_topSecondPaired_data_11_8,
    degreeTwelve_modelB_topSecondPaired_data_11_9]
  rfl

def degreeTwelveModelBFrontierBlocks :
    Fin 29 → List (InvolutionFrontierState 12) :=
  ![
    degreeTwelveModelBFrontierBlock00,
    degreeTwelveModelBFrontierBlock01,
    degreeTwelveModelBFrontierBlock02,
    degreeTwelveModelBFrontierBlock03,
    degreeTwelveModelBFrontierBlock04,
    degreeTwelveModelBFrontierBlock05,
    degreeTwelveModelBFrontierBlock06,
    degreeTwelveModelBFrontierBlock07,
    degreeTwelveModelBFrontierBlock08,
    degreeTwelveModelBFrontierBlock09,
    degreeTwelveModelBFrontierBlock10,
    degreeTwelveModelBFrontierBlock11,
    degreeTwelveModelBFrontierBlock12,
    degreeTwelveModelBFrontierBlock13,
    degreeTwelveModelBFrontierBlock14,
    degreeTwelveModelBFrontierBlock15,
    degreeTwelveModelBFrontierBlock16,
    degreeTwelveModelBFrontierBlock17,
    degreeTwelveModelBFrontierBlock18,
    degreeTwelveModelBFrontierBlock19,
    degreeTwelveModelBFrontierBlock20,
    degreeTwelveModelBFrontierBlock21,
    degreeTwelveModelBFrontierBlock22,
    degreeTwelveModelBFrontierBlock23,
    degreeTwelveModelBFrontierBlock24,
    degreeTwelveModelBFrontierBlock25,
    degreeTwelveModelBFrontierBlock26,
    degreeTwelveModelBFrontierBlock27,
    degreeTwelveModelBFrontierBlock28
  ]

theorem degreeTwelve_modelB_frontierBlocks_cover :
    (List.ofFn degreeTwelveModelBFrontierBlocks).flatten =
      compatibleInvolutionFrontierStates 12 model12B.x := by
  change
    ([
      degreeTwelveModelBFrontierBlock00,
      degreeTwelveModelBFrontierBlock01,
      degreeTwelveModelBFrontierBlock02,
      degreeTwelveModelBFrontierBlock03,
      degreeTwelveModelBFrontierBlock04,
      degreeTwelveModelBFrontierBlock05,
      degreeTwelveModelBFrontierBlock06,
      degreeTwelveModelBFrontierBlock07,
      degreeTwelveModelBFrontierBlock08,
      degreeTwelveModelBFrontierBlock09,
      degreeTwelveModelBFrontierBlock10,
      degreeTwelveModelBFrontierBlock11,
      degreeTwelveModelBFrontierBlock12,
      degreeTwelveModelBFrontierBlock13,
      degreeTwelveModelBFrontierBlock14,
      degreeTwelveModelBFrontierBlock15,
      degreeTwelveModelBFrontierBlock16,
      degreeTwelveModelBFrontierBlock17,
      degreeTwelveModelBFrontierBlock18,
      degreeTwelveModelBFrontierBlock19,
      degreeTwelveModelBFrontierBlock20,
      degreeTwelveModelBFrontierBlock21,
      degreeTwelveModelBFrontierBlock22,
      degreeTwelveModelBFrontierBlock23,
      degreeTwelveModelBFrontierBlock24,
      degreeTwelveModelBFrontierBlock25,
      degreeTwelveModelBFrontierBlock26,
      degreeTwelveModelBFrontierBlock27,
      degreeTwelveModelBFrontierBlock28
    ] : List (List (InvolutionFrontierState 12))).flatten = _
  rw [← degreeTwelve_modelB_frontierBlock_data_0]
  rw [← degreeTwelve_modelB_frontierBlock_data_1]
  rw [← degreeTwelve_modelB_frontierBlock_data_2]
  rw [← degreeTwelve_modelB_frontierBlock_data_3]
  rw [← degreeTwelve_modelB_frontierBlock_data_4]
  rw [← degreeTwelve_modelB_frontierBlock_data_5]
  rw [← degreeTwelve_modelB_frontierBlock_data_6]
  rw [← degreeTwelve_modelB_frontierBlock_data_7]
  rw [← degreeTwelve_modelB_frontierBlock_data_8]
  rw [← degreeTwelve_modelB_frontierBlock_data_9]
  rw [← degreeTwelve_modelB_frontierBlock_data_10]
  rw [← degreeTwelve_modelB_frontierBlock_data_11]
  rw [← degreeTwelve_modelB_frontierBlock_data_12]
  rw [← degreeTwelve_modelB_frontierBlock_data_13]
  rw [← degreeTwelve_modelB_frontierBlock_data_14]
  rw [← degreeTwelve_modelB_frontierBlock_data_15]
  rw [← degreeTwelve_modelB_frontierBlock_data_16]
  rw [← degreeTwelve_modelB_frontierBlock_data_17]
  rw [← degreeTwelve_modelB_frontierBlock_data_18]
  rw [← degreeTwelve_modelB_frontierBlock_data_19]
  rw [← degreeTwelve_modelB_frontierBlock_data_20]
  rw [← degreeTwelve_modelB_frontierBlock_data_21]
  rw [← degreeTwelve_modelB_frontierBlock_data_22]
  rw [← degreeTwelve_modelB_frontierBlock_data_23]
  rw [← degreeTwelve_modelB_frontierBlock_data_24]
  rw [← degreeTwelve_modelB_frontierBlock_data_25]
  rw [← degreeTwelve_modelB_frontierBlock_data_26]
  rw [← degreeTwelve_modelB_frontierBlock_data_27]
  rw [← degreeTwelve_modelB_frontierBlock_data_28]
  simpa [List.ofFn_succ] using
    (involutionFrontierStateBlocks_append_tail
      12 16 28 model12B.x)

end

end Submission.Section7LowIndexSearch
