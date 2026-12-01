module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierStates00
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierStates01
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierStates02
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierStates03
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierStates04
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierStates05
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierStates06
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierStates07
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierStates08
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierStates09

@[expose] public section

/-! Explicit depth-12 frontier data for degree-12 model A. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

/-! The top-level involution search has one fixed-root branch followed by
eleven paired-root branches.  Exposing only this shallow decomposition lets
the later blocks resume from a small suffix instead of reducing the entire
frontier prefix again. -/

def degreeTwelveModelAFrontierRootChoices : List (Fin 12) :=
  (List.finRange 12).tail

def degreeTwelveModelAFixedRootBranch :
    List (InvolutionFrontierState 12) :=
  compatibleInvolutionFrontierStatesAux model12A.x 11 12
    degreeTwelveModelAFrontierRootChoices 1

def degreeTwelveModelAPairedRootBranch (c : Fin 12) :
    List (InvolutionFrontierState 12) :=
  compatibleInvolutionFrontierStatesAux model12A.x 11 12
    (degreeTwelveModelAFrontierRootChoices.erase c)
    (Equiv.swap 0 c * 1)

def degreeTwelveModelAPairedRootSuffix (k : ℕ) :
    List (InvolutionFrontierState 12) :=
  (degreeTwelveModelAFrontierRootChoices.drop k).flatMap
    degreeTwelveModelAPairedRootBranch

theorem degreeTwelve_modelA_root_partial :
    partialCubeCompatibleB model12A.x 1 (List.finRange 12) = true := by
  rfl

theorem degreeTwelve_modelA_root_cover :
    compatibleInvolutionFrontierStates 12 model12A.x =
      degreeTwelveModelAFixedRootBranch ++
        degreeTwelveModelAPairedRootSuffix 0 := by
  change compatibleInvolutionFrontierStatesAux model12A.x 12 13
    (List.finRange 12) 1 = _
  rw [compatibleInvolutionFrontierStatesAux.eq_def]
  simp only
  rw [if_pos degreeTwelve_modelA_root_partial]
  rfl

theorem degreeTwelve_modelA_fixedRootBranch_take_length :
    (degreeTwelveModelAFixedRootBranch.take 80).length = 80 := by
  rfl

theorem degreeTwelve_modelA_fixedRootBranch_drop_length :
    (degreeTwelveModelAFixedRootBranch.drop 80).length = 62 := by
  rfl

theorem degreeTwelve_modelA_fixedRootBranch_length :
    degreeTwelveModelAFixedRootBranch.length = 142 := by
  rw [← List.take_append_drop 80 degreeTwelveModelAFixedRootBranch,
    List.length_append, degreeTwelve_modelA_fixedRootBranch_take_length,
    degreeTwelve_modelA_fixedRootBranch_drop_length]

theorem degreeTwelve_modelA_frontier_drop_142 :
    (compatibleInvolutionFrontierStates 12 model12A.x).drop 142 =
      degreeTwelveModelAPairedRootSuffix 0 := by
  rw [degreeTwelve_modelA_root_cover,
    ← degreeTwelve_modelA_fixedRootBranch_length,
    List.drop_append_length]

theorem degreeTwelve_modelA_pairedRootSuffix_cons_0 :
    degreeTwelveModelAPairedRootSuffix 0 =
      degreeTwelveModelAPairedRootBranch 1 ++
        degreeTwelveModelAPairedRootSuffix 1 := by
  rfl

theorem degreeTwelve_modelA_pairedRootSuffix_cons_1 :
    degreeTwelveModelAPairedRootSuffix 1 =
      degreeTwelveModelAPairedRootBranch 2 ++
        degreeTwelveModelAPairedRootSuffix 2 := by
  rfl

theorem degreeTwelve_modelA_pairedRootSuffix_cons_2 :
    degreeTwelveModelAPairedRootSuffix 2 =
      degreeTwelveModelAPairedRootBranch 3 ++
        degreeTwelveModelAPairedRootSuffix 3 := by
  rfl

theorem degreeTwelve_modelA_pairedRootSuffix_cons_3 :
    degreeTwelveModelAPairedRootSuffix 3 =
      degreeTwelveModelAPairedRootBranch 4 ++
        degreeTwelveModelAPairedRootSuffix 4 := by
  rfl

theorem degreeTwelve_modelA_pairedRootSuffix_cons_4 :
    degreeTwelveModelAPairedRootSuffix 4 =
      degreeTwelveModelAPairedRootBranch 5 ++
        degreeTwelveModelAPairedRootSuffix 5 := by
  rfl

theorem degreeTwelve_modelA_pairedRootSuffix_cons_5 :
    degreeTwelveModelAPairedRootSuffix 5 =
      degreeTwelveModelAPairedRootBranch 6 ++
        degreeTwelveModelAPairedRootSuffix 6 := by
  rfl

theorem degreeTwelve_modelA_pairedRootSuffix_cons_6 :
    degreeTwelveModelAPairedRootSuffix 6 =
      degreeTwelveModelAPairedRootBranch 7 ++
        degreeTwelveModelAPairedRootSuffix 7 := by
  rfl

theorem degreeTwelve_modelA_pairedRootSuffix_cons_7 :
    degreeTwelveModelAPairedRootSuffix 7 =
      degreeTwelveModelAPairedRootBranch 8 ++
        degreeTwelveModelAPairedRootSuffix 8 := by
  rfl

theorem degreeTwelve_modelA_pairedRootSuffix_cons_8 :
    degreeTwelveModelAPairedRootSuffix 8 =
      degreeTwelveModelAPairedRootBranch 9 ++
        degreeTwelveModelAPairedRootSuffix 9 := by
  rfl

theorem degreeTwelve_modelA_pairedRootSuffix_cons_9 :
    degreeTwelveModelAPairedRootSuffix 9 =
      degreeTwelveModelAPairedRootBranch 10 ++
        degreeTwelveModelAPairedRootSuffix 10 := by
  rfl

theorem degreeTwelve_modelA_pairedRootBranch_one_take_length :
    ((degreeTwelveModelAPairedRootBranch 1).take 48).length = 48 := by
  rfl

theorem degreeTwelve_modelA_pairedRootBranch_one_drop_take_length :
    (((degreeTwelveModelAPairedRootBranch 1).drop 48).take 48).length = 48 := by
  rfl

theorem degreeTwelve_modelA_pairedRootBranch_one_drop_drop_length :
    (((degreeTwelveModelAPairedRootBranch 1).drop 48).drop 48).length = 24 := by
  rfl

theorem degreeTwelve_modelA_pairedRootBranch_one_drop_length :
    ((degreeTwelveModelAPairedRootBranch 1).drop 48).length = 72 := by
  rw [← List.take_append_drop 48
      ((degreeTwelveModelAPairedRootBranch 1).drop 48),
    List.length_append,
    degreeTwelve_modelA_pairedRootBranch_one_drop_take_length,
    degreeTwelve_modelA_pairedRootBranch_one_drop_drop_length]

theorem degreeTwelve_modelA_pairedRootBranch_one_length :
    (degreeTwelveModelAPairedRootBranch 1).length = 120 := by
  rw [← List.take_append_drop 48
      (degreeTwelveModelAPairedRootBranch 1),
    List.length_append,
    degreeTwelve_modelA_pairedRootBranch_one_take_length,
    degreeTwelve_modelA_pairedRootBranch_one_drop_length]

theorem degreeTwelve_modelA_pairedRootBranch_two_take_length :
    ((degreeTwelveModelAPairedRootBranch 2).take 48).length = 48 := by
  rfl

theorem degreeTwelve_modelA_pairedRootBranch_two_drop_take_length :
    (((degreeTwelveModelAPairedRootBranch 2).drop 48).take 48).length = 48 := by
  rfl

theorem degreeTwelve_modelA_pairedRootBranch_two_drop_drop_length :
    (((degreeTwelveModelAPairedRootBranch 2).drop 48).drop 48).length = 24 := by
  rfl

theorem degreeTwelve_modelA_pairedRootBranch_two_drop_length :
    ((degreeTwelveModelAPairedRootBranch 2).drop 48).length = 72 := by
  rw [← List.take_append_drop 48
      ((degreeTwelveModelAPairedRootBranch 2).drop 48),
    List.length_append,
    degreeTwelve_modelA_pairedRootBranch_two_drop_take_length,
    degreeTwelve_modelA_pairedRootBranch_two_drop_drop_length]

theorem degreeTwelve_modelA_pairedRootBranch_two_length :
    (degreeTwelveModelAPairedRootBranch 2).length = 120 := by
  rw [← List.take_append_drop 48
      (degreeTwelveModelAPairedRootBranch 2),
    List.length_append,
    degreeTwelve_modelA_pairedRootBranch_two_take_length,
    degreeTwelve_modelA_pairedRootBranch_two_drop_length]

theorem degreeTwelve_modelA_pairedRootBranch_three_length :
    (degreeTwelveModelAPairedRootBranch 3).length = 20 := by rfl

theorem degreeTwelve_modelA_pairedRootBranch_four_length :
    (degreeTwelveModelAPairedRootBranch 4).length = 20 := by rfl

theorem degreeTwelve_modelA_pairedRootBranch_five_length :
    (degreeTwelveModelAPairedRootBranch 5).length = 20 := by rfl

theorem degreeTwelve_modelA_pairedRootBranch_six_length :
    (degreeTwelveModelAPairedRootBranch 6).length = 20 := by rfl

theorem degreeTwelve_modelA_pairedRootBranch_seven_length :
    (degreeTwelveModelAPairedRootBranch 7).length = 20 := by rfl

theorem degreeTwelve_modelA_pairedRootBranch_eight_length :
    (degreeTwelveModelAPairedRootBranch 8).length = 20 := by rfl

theorem degreeTwelve_modelA_pairedRootBranch_nine_length :
    (degreeTwelveModelAPairedRootBranch 9).length = 40 := by rfl

theorem degreeTwelve_modelA_pairedRootBranch_ten_length :
    (degreeTwelveModelAPairedRootBranch 10).length = 40 := by rfl

theorem degreeTwelve_modelA_pairedRootSuffix_drop_0 :
    (degreeTwelveModelAPairedRootSuffix 0).drop 120 =
      degreeTwelveModelAPairedRootSuffix 1 := by
  rw [degreeTwelve_modelA_pairedRootSuffix_cons_0,
    ← degreeTwelve_modelA_pairedRootBranch_one_length,
    List.drop_append_length]

theorem degreeTwelve_modelA_pairedRootSuffix_drop_1 :
    (degreeTwelveModelAPairedRootSuffix 1).drop 120 =
      degreeTwelveModelAPairedRootSuffix 2 := by
  rw [degreeTwelve_modelA_pairedRootSuffix_cons_1,
    ← degreeTwelve_modelA_pairedRootBranch_two_length,
    List.drop_append_length]

theorem degreeTwelve_modelA_pairedRootSuffix_drop_2 :
    (degreeTwelveModelAPairedRootSuffix 2).drop 20 =
      degreeTwelveModelAPairedRootSuffix 3 := by
  rw [degreeTwelve_modelA_pairedRootSuffix_cons_2,
    ← degreeTwelve_modelA_pairedRootBranch_three_length,
    List.drop_append_length]

theorem degreeTwelve_modelA_pairedRootSuffix_drop_3 :
    (degreeTwelveModelAPairedRootSuffix 3).drop 20 =
      degreeTwelveModelAPairedRootSuffix 4 := by
  rw [degreeTwelve_modelA_pairedRootSuffix_cons_3,
    ← degreeTwelve_modelA_pairedRootBranch_four_length,
    List.drop_append_length]

theorem degreeTwelve_modelA_pairedRootSuffix_drop_4 :
    (degreeTwelveModelAPairedRootSuffix 4).drop 20 =
      degreeTwelveModelAPairedRootSuffix 5 := by
  rw [degreeTwelve_modelA_pairedRootSuffix_cons_4,
    ← degreeTwelve_modelA_pairedRootBranch_five_length,
    List.drop_append_length]

theorem degreeTwelve_modelA_pairedRootSuffix_drop_5 :
    (degreeTwelveModelAPairedRootSuffix 5).drop 20 =
      degreeTwelveModelAPairedRootSuffix 6 := by
  rw [degreeTwelve_modelA_pairedRootSuffix_cons_5,
    ← degreeTwelve_modelA_pairedRootBranch_six_length,
    List.drop_append_length]

theorem degreeTwelve_modelA_pairedRootSuffix_drop_6 :
    (degreeTwelveModelAPairedRootSuffix 6).drop 20 =
      degreeTwelveModelAPairedRootSuffix 7 := by
  rw [degreeTwelve_modelA_pairedRootSuffix_cons_6,
    ← degreeTwelve_modelA_pairedRootBranch_seven_length,
    List.drop_append_length]

theorem degreeTwelve_modelA_pairedRootSuffix_drop_7 :
    (degreeTwelveModelAPairedRootSuffix 7).drop 20 =
      degreeTwelveModelAPairedRootSuffix 8 := by
  rw [degreeTwelve_modelA_pairedRootSuffix_cons_7,
    ← degreeTwelve_modelA_pairedRootBranch_eight_length,
    List.drop_append_length]

theorem degreeTwelve_modelA_pairedRootSuffix_drop_8 :
    (degreeTwelveModelAPairedRootSuffix 8).drop 40 =
      degreeTwelveModelAPairedRootSuffix 9 := by
  rw [degreeTwelve_modelA_pairedRootSuffix_cons_8,
    ← degreeTwelve_modelA_pairedRootBranch_nine_length,
    List.drop_append_length]

theorem degreeTwelve_modelA_pairedRootSuffix_drop_9 :
    (degreeTwelveModelAPairedRootSuffix 9).drop 40 =
      degreeTwelveModelAPairedRootSuffix 10 := by
  rw [degreeTwelve_modelA_pairedRootSuffix_cons_9,
    ← degreeTwelve_modelA_pairedRootBranch_ten_length,
    List.drop_append_length]

def degreeTwelveModelAPairedRootCheckpointOne :
    List (InvolutionFrontierState 12) :=
  (degreeTwelveModelAPairedRootBranch 1).drop 80 ++
    degreeTwelveModelAPairedRootSuffix 1

theorem degreeTwelve_modelA_pairedRootSuffix_drop_80_zero :
    (degreeTwelveModelAPairedRootSuffix 0).drop 80 =
      degreeTwelveModelAPairedRootCheckpointOne := by
  rw [degreeTwelve_modelA_pairedRootSuffix_cons_0,
    List.drop_append_of_le_length (by
      rw [degreeTwelve_modelA_pairedRootBranch_one_length]
      omega)]
  rfl

theorem degreeTwelve_modelA_frontier_drop_222 :
    (compatibleInvolutionFrontierStates 12 model12A.x).drop 222 =
      degreeTwelveModelAPairedRootCheckpointOne := by
  rw [show 222 = 142 + 80 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_142,
    degreeTwelve_modelA_pairedRootSuffix_drop_80_zero]

def degreeTwelveModelAPairedRootCheckpointTwo :
    List (InvolutionFrontierState 12) :=
  (degreeTwelveModelAPairedRootBranch 2).drop 80 ++
    degreeTwelveModelAPairedRootSuffix 2

theorem degreeTwelve_modelA_pairedRootSuffix_drop_80_one :
    (degreeTwelveModelAPairedRootSuffix 1).drop 80 =
      degreeTwelveModelAPairedRootCheckpointTwo := by
  rw [degreeTwelve_modelA_pairedRootSuffix_cons_1,
    List.drop_append_of_le_length (by
      rw [degreeTwelve_modelA_pairedRootBranch_two_length]
      omega)]
  rfl

theorem degreeTwelve_modelA_frontier_drop_262 :
    (compatibleInvolutionFrontierStates 12 model12A.x).drop 262 =
      degreeTwelveModelAPairedRootSuffix 1 := by
  rw [show 262 = 142 + 120 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_142,
    degreeTwelve_modelA_pairedRootSuffix_drop_0]

theorem degreeTwelve_modelA_frontier_drop_342 :
    (compatibleInvolutionFrontierStates 12 model12A.x).drop 342 =
      degreeTwelveModelAPairedRootCheckpointTwo := by
  rw [show 342 = 262 + 80 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_262,
    degreeTwelve_modelA_pairedRootSuffix_drop_80_one]

theorem degreeTwelve_modelA_frontier_drop_382 :
    (compatibleInvolutionFrontierStates 12 model12A.x).drop 382 =
      degreeTwelveModelAPairedRootSuffix 2 := by
  rw [show 382 = 262 + 120 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_262,
    degreeTwelve_modelA_pairedRootSuffix_drop_1]

theorem degreeTwelve_modelA_frontier_drop_402 :
    (compatibleInvolutionFrontierStates 12 model12A.x).drop 402 =
      degreeTwelveModelAPairedRootSuffix 3 := by
  rw [show 402 = 382 + 20 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_382,
    degreeTwelve_modelA_pairedRootSuffix_drop_2]

theorem degreeTwelve_modelA_frontier_drop_422 :
    (compatibleInvolutionFrontierStates 12 model12A.x).drop 422 =
      degreeTwelveModelAPairedRootSuffix 4 := by
  rw [show 422 = 402 + 20 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_402,
    degreeTwelve_modelA_pairedRootSuffix_drop_3]

theorem degreeTwelve_modelA_frontier_drop_442 :
    (compatibleInvolutionFrontierStates 12 model12A.x).drop 442 =
      degreeTwelveModelAPairedRootSuffix 5 := by
  rw [show 442 = 422 + 20 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_422,
    degreeTwelve_modelA_pairedRootSuffix_drop_4]

theorem degreeTwelve_modelA_frontier_drop_462 :
    (compatibleInvolutionFrontierStates 12 model12A.x).drop 462 =
      degreeTwelveModelAPairedRootSuffix 6 := by
  rw [show 462 = 442 + 20 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_442,
    degreeTwelve_modelA_pairedRootSuffix_drop_5]

theorem degreeTwelve_modelA_frontier_drop_482 :
    (compatibleInvolutionFrontierStates 12 model12A.x).drop 482 =
      degreeTwelveModelAPairedRootSuffix 7 := by
  rw [show 482 = 462 + 20 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_462,
    degreeTwelve_modelA_pairedRootSuffix_drop_6]

theorem degreeTwelve_modelA_frontier_drop_502 :
    (compatibleInvolutionFrontierStates 12 model12A.x).drop 502 =
      degreeTwelveModelAPairedRootSuffix 8 := by
  rw [show 502 = 482 + 20 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_482,
    degreeTwelve_modelA_pairedRootSuffix_drop_7]

theorem degreeTwelve_modelA_frontier_drop_542 :
    (compatibleInvolutionFrontierStates 12 model12A.x).drop 542 =
      degreeTwelveModelAPairedRootSuffix 9 := by
  rw [show 542 = 502 + 40 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_502,
    degreeTwelve_modelA_pairedRootSuffix_drop_8]

theorem degreeTwelve_modelA_frontier_drop_582 :
    (compatibleInvolutionFrontierStates 12 model12A.x).drop 582 =
      degreeTwelveModelAPairedRootSuffix 10 := by
  rw [show 582 = 542 + 40 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_542,
    degreeTwelve_modelA_pairedRootSuffix_drop_9]

def degreeTwelveModelAFrontierBlock00 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState000,
    degreeTwelveModelAFrontierState001,
    degreeTwelveModelAFrontierState002,
    degreeTwelveModelAFrontierState003,
    degreeTwelveModelAFrontierState004,
    degreeTwelveModelAFrontierState005,
    degreeTwelveModelAFrontierState006,
    degreeTwelveModelAFrontierState007,
    degreeTwelveModelAFrontierState008,
    degreeTwelveModelAFrontierState009,
    degreeTwelveModelAFrontierState010,
    degreeTwelveModelAFrontierState011,
    degreeTwelveModelAFrontierState012,
    degreeTwelveModelAFrontierState013,
    degreeTwelveModelAFrontierState014,
    degreeTwelveModelAFrontierState015
  ]

theorem degreeTwelve_modelA_frontierBlock_data_0 :
    involutionFrontierStateBlock 12 16 0 model12A.x = degreeTwelveModelAFrontierBlock00 := by rfl

def degreeTwelveModelAFrontierBlock01 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState016,
    degreeTwelveModelAFrontierState017,
    degreeTwelveModelAFrontierState018,
    degreeTwelveModelAFrontierState019,
    degreeTwelveModelAFrontierState020,
    degreeTwelveModelAFrontierState021,
    degreeTwelveModelAFrontierState022,
    degreeTwelveModelAFrontierState023,
    degreeTwelveModelAFrontierState024,
    degreeTwelveModelAFrontierState025,
    degreeTwelveModelAFrontierState026,
    degreeTwelveModelAFrontierState027,
    degreeTwelveModelAFrontierState028,
    degreeTwelveModelAFrontierState029,
    degreeTwelveModelAFrontierState030,
    degreeTwelveModelAFrontierState031
  ]

theorem degreeTwelve_modelA_frontierBlock_data_1 :
    involutionFrontierStateBlock 12 16 1 model12A.x = degreeTwelveModelAFrontierBlock01 := by rfl

def degreeTwelveModelAFrontierBlock02 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState032,
    degreeTwelveModelAFrontierState033,
    degreeTwelveModelAFrontierState034,
    degreeTwelveModelAFrontierState035,
    degreeTwelveModelAFrontierState036,
    degreeTwelveModelAFrontierState037,
    degreeTwelveModelAFrontierState038,
    degreeTwelveModelAFrontierState039,
    degreeTwelveModelAFrontierState040,
    degreeTwelveModelAFrontierState041,
    degreeTwelveModelAFrontierState042,
    degreeTwelveModelAFrontierState043,
    degreeTwelveModelAFrontierState044,
    degreeTwelveModelAFrontierState045,
    degreeTwelveModelAFrontierState046,
    degreeTwelveModelAFrontierState047
  ]

theorem degreeTwelve_modelA_frontierBlock_data_2 :
    involutionFrontierStateBlock 12 16 2 model12A.x = degreeTwelveModelAFrontierBlock02 := by rfl

def degreeTwelveModelAFrontierBlock03 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState048,
    degreeTwelveModelAFrontierState049,
    degreeTwelveModelAFrontierState050,
    degreeTwelveModelAFrontierState051,
    degreeTwelveModelAFrontierState052,
    degreeTwelveModelAFrontierState053,
    degreeTwelveModelAFrontierState054,
    degreeTwelveModelAFrontierState055,
    degreeTwelveModelAFrontierState056,
    degreeTwelveModelAFrontierState057,
    degreeTwelveModelAFrontierState058,
    degreeTwelveModelAFrontierState059,
    degreeTwelveModelAFrontierState060,
    degreeTwelveModelAFrontierState061,
    degreeTwelveModelAFrontierState062,
    degreeTwelveModelAFrontierState063
  ]

theorem degreeTwelve_modelA_frontierBlock_data_3 :
    involutionFrontierStateBlock 12 16 3 model12A.x = degreeTwelveModelAFrontierBlock03 := by rfl

def degreeTwelveModelAFrontierBlock04 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState064,
    degreeTwelveModelAFrontierState065,
    degreeTwelveModelAFrontierState066,
    degreeTwelveModelAFrontierState067,
    degreeTwelveModelAFrontierState068,
    degreeTwelveModelAFrontierState069,
    degreeTwelveModelAFrontierState070,
    degreeTwelveModelAFrontierState071,
    degreeTwelveModelAFrontierState072,
    degreeTwelveModelAFrontierState073,
    degreeTwelveModelAFrontierState074,
    degreeTwelveModelAFrontierState075,
    degreeTwelveModelAFrontierState076,
    degreeTwelveModelAFrontierState077,
    degreeTwelveModelAFrontierState078,
    degreeTwelveModelAFrontierState079
  ]

theorem degreeTwelve_modelA_frontierBlock_data_4 :
    involutionFrontierStateBlock 12 16 4 model12A.x = degreeTwelveModelAFrontierBlock04 := by rfl

def degreeTwelveModelAFrontierBlock05 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState080,
    degreeTwelveModelAFrontierState081,
    degreeTwelveModelAFrontierState082,
    degreeTwelveModelAFrontierState083,
    degreeTwelveModelAFrontierState084,
    degreeTwelveModelAFrontierState085,
    degreeTwelveModelAFrontierState086,
    degreeTwelveModelAFrontierState087,
    degreeTwelveModelAFrontierState088,
    degreeTwelveModelAFrontierState089,
    degreeTwelveModelAFrontierState090,
    degreeTwelveModelAFrontierState091,
    degreeTwelveModelAFrontierState092,
    degreeTwelveModelAFrontierState093,
    degreeTwelveModelAFrontierState094,
    degreeTwelveModelAFrontierState095
  ]

theorem degreeTwelve_modelA_frontierBlock_data_5 :
    involutionFrontierStateBlock 12 16 5 model12A.x = degreeTwelveModelAFrontierBlock05 := by rfl

def degreeTwelveModelAFrontierBlock06 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState096,
    degreeTwelveModelAFrontierState097,
    degreeTwelveModelAFrontierState098,
    degreeTwelveModelAFrontierState099,
    degreeTwelveModelAFrontierState100,
    degreeTwelveModelAFrontierState101,
    degreeTwelveModelAFrontierState102,
    degreeTwelveModelAFrontierState103,
    degreeTwelveModelAFrontierState104,
    degreeTwelveModelAFrontierState105,
    degreeTwelveModelAFrontierState106,
    degreeTwelveModelAFrontierState107,
    degreeTwelveModelAFrontierState108,
    degreeTwelveModelAFrontierState109,
    degreeTwelveModelAFrontierState110,
    degreeTwelveModelAFrontierState111
  ]

theorem degreeTwelve_modelA_frontierBlock_data_6 :
    involutionFrontierStateBlock 12 16 6 model12A.x = degreeTwelveModelAFrontierBlock06 := by rfl

def degreeTwelveModelAFrontierBlock07 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState112,
    degreeTwelveModelAFrontierState113,
    degreeTwelveModelAFrontierState114,
    degreeTwelveModelAFrontierState115,
    degreeTwelveModelAFrontierState116,
    degreeTwelveModelAFrontierState117,
    degreeTwelveModelAFrontierState118,
    degreeTwelveModelAFrontierState119,
    degreeTwelveModelAFrontierState120,
    degreeTwelveModelAFrontierState121,
    degreeTwelveModelAFrontierState122,
    degreeTwelveModelAFrontierState123,
    degreeTwelveModelAFrontierState124,
    degreeTwelveModelAFrontierState125,
    degreeTwelveModelAFrontierState126,
    degreeTwelveModelAFrontierState127
  ]

theorem degreeTwelve_modelA_frontierBlock_data_7 :
    involutionFrontierStateBlock 12 16 7 model12A.x = degreeTwelveModelAFrontierBlock07 := by rfl

def degreeTwelveModelAFrontierBlock08 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState128,
    degreeTwelveModelAFrontierState129,
    degreeTwelveModelAFrontierState130,
    degreeTwelveModelAFrontierState131,
    degreeTwelveModelAFrontierState132,
    degreeTwelveModelAFrontierState133,
    degreeTwelveModelAFrontierState134,
    degreeTwelveModelAFrontierState135,
    degreeTwelveModelAFrontierState136,
    degreeTwelveModelAFrontierState137,
    degreeTwelveModelAFrontierState138,
    degreeTwelveModelAFrontierState139,
    degreeTwelveModelAFrontierState140,
    degreeTwelveModelAFrontierState141,
    degreeTwelveModelAFrontierState142,
    degreeTwelveModelAFrontierState143
  ]

theorem degreeTwelve_modelA_frontierBlock_data_8 :
    involutionFrontierStateBlock 12 16 8 model12A.x = degreeTwelveModelAFrontierBlock08 := by rfl

def degreeTwelveModelAFrontierBlock09 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState144,
    degreeTwelveModelAFrontierState145,
    degreeTwelveModelAFrontierState146,
    degreeTwelveModelAFrontierState147,
    degreeTwelveModelAFrontierState148,
    degreeTwelveModelAFrontierState149,
    degreeTwelveModelAFrontierState150,
    degreeTwelveModelAFrontierState151,
    degreeTwelveModelAFrontierState152,
    degreeTwelveModelAFrontierState153,
    degreeTwelveModelAFrontierState154,
    degreeTwelveModelAFrontierState155,
    degreeTwelveModelAFrontierState156,
    degreeTwelveModelAFrontierState157,
    degreeTwelveModelAFrontierState158,
    degreeTwelveModelAFrontierState159
  ]

theorem degreeTwelve_modelA_frontierBlock_data_9 :
    involutionFrontierStateBlock 12 16 9 model12A.x = degreeTwelveModelAFrontierBlock09 := by
  change ((compatibleInvolutionFrontierStates 12 model12A.x).drop 144).take 16 = _
  rw [show 144 = 142 + 2 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_142]
  rfl

def degreeTwelveModelAFrontierBlock10 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState160,
    degreeTwelveModelAFrontierState161,
    degreeTwelveModelAFrontierState162,
    degreeTwelveModelAFrontierState163,
    degreeTwelveModelAFrontierState164,
    degreeTwelveModelAFrontierState165,
    degreeTwelveModelAFrontierState166,
    degreeTwelveModelAFrontierState167,
    degreeTwelveModelAFrontierState168,
    degreeTwelveModelAFrontierState169,
    degreeTwelveModelAFrontierState170,
    degreeTwelveModelAFrontierState171,
    degreeTwelveModelAFrontierState172,
    degreeTwelveModelAFrontierState173,
    degreeTwelveModelAFrontierState174,
    degreeTwelveModelAFrontierState175
  ]

theorem degreeTwelve_modelA_frontierBlock_data_10 :
    involutionFrontierStateBlock 12 16 10 model12A.x = degreeTwelveModelAFrontierBlock10 := by
  change ((compatibleInvolutionFrontierStates 12 model12A.x).drop 160).take 16 = _
  rw [show 160 = 142 + 18 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_142]
  rfl

def degreeTwelveModelAFrontierBlock11 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState176,
    degreeTwelveModelAFrontierState177,
    degreeTwelveModelAFrontierState178,
    degreeTwelveModelAFrontierState179,
    degreeTwelveModelAFrontierState180,
    degreeTwelveModelAFrontierState181,
    degreeTwelveModelAFrontierState182,
    degreeTwelveModelAFrontierState183,
    degreeTwelveModelAFrontierState184,
    degreeTwelveModelAFrontierState185,
    degreeTwelveModelAFrontierState186,
    degreeTwelveModelAFrontierState187,
    degreeTwelveModelAFrontierState188,
    degreeTwelveModelAFrontierState189,
    degreeTwelveModelAFrontierState190,
    degreeTwelveModelAFrontierState191
  ]

theorem degreeTwelve_modelA_frontierBlock_data_11 :
    involutionFrontierStateBlock 12 16 11 model12A.x = degreeTwelveModelAFrontierBlock11 := by
  change ((compatibleInvolutionFrontierStates 12 model12A.x).drop 176).take 16 = _
  rw [show 176 = 142 + 34 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_142]
  rfl

def degreeTwelveModelAFrontierBlock12 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState192,
    degreeTwelveModelAFrontierState193,
    degreeTwelveModelAFrontierState194,
    degreeTwelveModelAFrontierState195,
    degreeTwelveModelAFrontierState196,
    degreeTwelveModelAFrontierState197,
    degreeTwelveModelAFrontierState198,
    degreeTwelveModelAFrontierState199,
    degreeTwelveModelAFrontierState200,
    degreeTwelveModelAFrontierState201,
    degreeTwelveModelAFrontierState202,
    degreeTwelveModelAFrontierState203,
    degreeTwelveModelAFrontierState204,
    degreeTwelveModelAFrontierState205,
    degreeTwelveModelAFrontierState206,
    degreeTwelveModelAFrontierState207
  ]

theorem degreeTwelve_modelA_frontierBlock_data_12 :
    involutionFrontierStateBlock 12 16 12 model12A.x = degreeTwelveModelAFrontierBlock12 := by
  change ((compatibleInvolutionFrontierStates 12 model12A.x).drop 192).take 16 = _
  rw [show 192 = 142 + 50 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_142]
  rfl

def degreeTwelveModelAFrontierBlock13 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState208,
    degreeTwelveModelAFrontierState209,
    degreeTwelveModelAFrontierState210,
    degreeTwelveModelAFrontierState211,
    degreeTwelveModelAFrontierState212,
    degreeTwelveModelAFrontierState213,
    degreeTwelveModelAFrontierState214,
    degreeTwelveModelAFrontierState215,
    degreeTwelveModelAFrontierState216,
    degreeTwelveModelAFrontierState217,
    degreeTwelveModelAFrontierState218,
    degreeTwelveModelAFrontierState219,
    degreeTwelveModelAFrontierState220,
    degreeTwelveModelAFrontierState221,
    degreeTwelveModelAFrontierState222,
    degreeTwelveModelAFrontierState223
  ]

theorem degreeTwelve_modelA_frontierBlock_data_13 :
    involutionFrontierStateBlock 12 16 13 model12A.x = degreeTwelveModelAFrontierBlock13 := by
  change ((compatibleInvolutionFrontierStates 12 model12A.x).drop 208).take 16 = _
  rw [show 208 = 142 + 66 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_142]
  rfl

def degreeTwelveModelAFrontierBlock14 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState224,
    degreeTwelveModelAFrontierState225,
    degreeTwelveModelAFrontierState226,
    degreeTwelveModelAFrontierState227,
    degreeTwelveModelAFrontierState228,
    degreeTwelveModelAFrontierState229,
    degreeTwelveModelAFrontierState230,
    degreeTwelveModelAFrontierState231,
    degreeTwelveModelAFrontierState232,
    degreeTwelveModelAFrontierState233,
    degreeTwelveModelAFrontierState234,
    degreeTwelveModelAFrontierState235,
    degreeTwelveModelAFrontierState236,
    degreeTwelveModelAFrontierState237,
    degreeTwelveModelAFrontierState238,
    degreeTwelveModelAFrontierState239
  ]

theorem degreeTwelve_modelA_frontierBlock_data_14 :
    involutionFrontierStateBlock 12 16 14 model12A.x = degreeTwelveModelAFrontierBlock14 := by
  change ((compatibleInvolutionFrontierStates 12 model12A.x).drop 224).take 16 = _
  rw [show 224 = 222 + 2 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_222]
  rfl

def degreeTwelveModelAFrontierBlock15 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState240,
    degreeTwelveModelAFrontierState241,
    degreeTwelveModelAFrontierState242,
    degreeTwelveModelAFrontierState243,
    degreeTwelveModelAFrontierState244,
    degreeTwelveModelAFrontierState245,
    degreeTwelveModelAFrontierState246,
    degreeTwelveModelAFrontierState247,
    degreeTwelveModelAFrontierState248,
    degreeTwelveModelAFrontierState249,
    degreeTwelveModelAFrontierState250,
    degreeTwelveModelAFrontierState251,
    degreeTwelveModelAFrontierState252,
    degreeTwelveModelAFrontierState253,
    degreeTwelveModelAFrontierState254,
    degreeTwelveModelAFrontierState255
  ]

theorem degreeTwelve_modelA_frontierBlock_data_15 :
    involutionFrontierStateBlock 12 16 15 model12A.x = degreeTwelveModelAFrontierBlock15 := by
  change ((compatibleInvolutionFrontierStates 12 model12A.x).drop 240).take 16 = _
  rw [show 240 = 222 + 18 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_222]
  rfl

def degreeTwelveModelAFrontierBlock16 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState256,
    degreeTwelveModelAFrontierState257,
    degreeTwelveModelAFrontierState258,
    degreeTwelveModelAFrontierState259,
    degreeTwelveModelAFrontierState260,
    degreeTwelveModelAFrontierState261,
    degreeTwelveModelAFrontierState262,
    degreeTwelveModelAFrontierState263,
    degreeTwelveModelAFrontierState264,
    degreeTwelveModelAFrontierState265,
    degreeTwelveModelAFrontierState266,
    degreeTwelveModelAFrontierState267,
    degreeTwelveModelAFrontierState268,
    degreeTwelveModelAFrontierState269,
    degreeTwelveModelAFrontierState270,
    degreeTwelveModelAFrontierState271
  ]

theorem degreeTwelve_modelA_frontierBlock_data_16 :
    involutionFrontierStateBlock 12 16 16 model12A.x = degreeTwelveModelAFrontierBlock16 := by
  change ((compatibleInvolutionFrontierStates 12 model12A.x).drop 256).take 16 = _
  rw [show 256 = 222 + 34 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_222]
  rfl

def degreeTwelveModelAFrontierBlock17 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState272,
    degreeTwelveModelAFrontierState273,
    degreeTwelveModelAFrontierState274,
    degreeTwelveModelAFrontierState275,
    degreeTwelveModelAFrontierState276,
    degreeTwelveModelAFrontierState277,
    degreeTwelveModelAFrontierState278,
    degreeTwelveModelAFrontierState279,
    degreeTwelveModelAFrontierState280,
    degreeTwelveModelAFrontierState281,
    degreeTwelveModelAFrontierState282,
    degreeTwelveModelAFrontierState283,
    degreeTwelveModelAFrontierState284,
    degreeTwelveModelAFrontierState285,
    degreeTwelveModelAFrontierState286,
    degreeTwelveModelAFrontierState287
  ]

theorem degreeTwelve_modelA_frontierBlock_data_17 :
    involutionFrontierStateBlock 12 16 17 model12A.x = degreeTwelveModelAFrontierBlock17 := by
  change ((compatibleInvolutionFrontierStates 12 model12A.x).drop 272).take 16 = _
  rw [show 272 = 262 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_262]
  rfl

def degreeTwelveModelAFrontierBlock18 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState288,
    degreeTwelveModelAFrontierState289,
    degreeTwelveModelAFrontierState290,
    degreeTwelveModelAFrontierState291,
    degreeTwelveModelAFrontierState292,
    degreeTwelveModelAFrontierState293,
    degreeTwelveModelAFrontierState294,
    degreeTwelveModelAFrontierState295,
    degreeTwelveModelAFrontierState296,
    degreeTwelveModelAFrontierState297,
    degreeTwelveModelAFrontierState298,
    degreeTwelveModelAFrontierState299,
    degreeTwelveModelAFrontierState300,
    degreeTwelveModelAFrontierState301,
    degreeTwelveModelAFrontierState302,
    degreeTwelveModelAFrontierState303
  ]

theorem degreeTwelve_modelA_frontierBlock_data_18 :
    involutionFrontierStateBlock 12 16 18 model12A.x = degreeTwelveModelAFrontierBlock18 := by
  change ((compatibleInvolutionFrontierStates 12 model12A.x).drop 288).take 16 = _
  rw [show 288 = 262 + 26 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_262]
  rfl

def degreeTwelveModelAFrontierBlock19 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState304,
    degreeTwelveModelAFrontierState305,
    degreeTwelveModelAFrontierState306,
    degreeTwelveModelAFrontierState307,
    degreeTwelveModelAFrontierState308,
    degreeTwelveModelAFrontierState309,
    degreeTwelveModelAFrontierState310,
    degreeTwelveModelAFrontierState311,
    degreeTwelveModelAFrontierState312,
    degreeTwelveModelAFrontierState313,
    degreeTwelveModelAFrontierState314,
    degreeTwelveModelAFrontierState315,
    degreeTwelveModelAFrontierState316,
    degreeTwelveModelAFrontierState317,
    degreeTwelveModelAFrontierState318,
    degreeTwelveModelAFrontierState319
  ]

theorem degreeTwelve_modelA_frontierBlock_data_19 :
    involutionFrontierStateBlock 12 16 19 model12A.x = degreeTwelveModelAFrontierBlock19 := by
  change ((compatibleInvolutionFrontierStates 12 model12A.x).drop 304).take 16 = _
  rw [show 304 = 262 + 42 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_262]
  rfl

def degreeTwelveModelAFrontierBlock20 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState320,
    degreeTwelveModelAFrontierState321,
    degreeTwelveModelAFrontierState322,
    degreeTwelveModelAFrontierState323,
    degreeTwelveModelAFrontierState324,
    degreeTwelveModelAFrontierState325,
    degreeTwelveModelAFrontierState326,
    degreeTwelveModelAFrontierState327,
    degreeTwelveModelAFrontierState328,
    degreeTwelveModelAFrontierState329,
    degreeTwelveModelAFrontierState330,
    degreeTwelveModelAFrontierState331,
    degreeTwelveModelAFrontierState332,
    degreeTwelveModelAFrontierState333,
    degreeTwelveModelAFrontierState334,
    degreeTwelveModelAFrontierState335
  ]

theorem degreeTwelve_modelA_frontierBlock_data_20 :
    involutionFrontierStateBlock 12 16 20 model12A.x = degreeTwelveModelAFrontierBlock20 := by
  change ((compatibleInvolutionFrontierStates 12 model12A.x).drop 320).take 16 = _
  rw [show 320 = 262 + 58 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_262]
  rfl

def degreeTwelveModelAFrontierBlock21 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState336,
    degreeTwelveModelAFrontierState337,
    degreeTwelveModelAFrontierState338,
    degreeTwelveModelAFrontierState339,
    degreeTwelveModelAFrontierState340,
    degreeTwelveModelAFrontierState341,
    degreeTwelveModelAFrontierState342,
    degreeTwelveModelAFrontierState343,
    degreeTwelveModelAFrontierState344,
    degreeTwelveModelAFrontierState345,
    degreeTwelveModelAFrontierState346,
    degreeTwelveModelAFrontierState347,
    degreeTwelveModelAFrontierState348,
    degreeTwelveModelAFrontierState349,
    degreeTwelveModelAFrontierState350,
    degreeTwelveModelAFrontierState351
  ]

theorem degreeTwelve_modelA_frontierBlock_data_21 :
    involutionFrontierStateBlock 12 16 21 model12A.x = degreeTwelveModelAFrontierBlock21 := by
  change ((compatibleInvolutionFrontierStates 12 model12A.x).drop 336).take 16 = _
  rw [show 336 = 262 + 74 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_262]
  rfl

def degreeTwelveModelAFrontierBlock22 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState352,
    degreeTwelveModelAFrontierState353,
    degreeTwelveModelAFrontierState354,
    degreeTwelveModelAFrontierState355,
    degreeTwelveModelAFrontierState356,
    degreeTwelveModelAFrontierState357,
    degreeTwelveModelAFrontierState358,
    degreeTwelveModelAFrontierState359,
    degreeTwelveModelAFrontierState360,
    degreeTwelveModelAFrontierState361,
    degreeTwelveModelAFrontierState362,
    degreeTwelveModelAFrontierState363,
    degreeTwelveModelAFrontierState364,
    degreeTwelveModelAFrontierState365,
    degreeTwelveModelAFrontierState366,
    degreeTwelveModelAFrontierState367
  ]

theorem degreeTwelve_modelA_frontierBlock_data_22 :
    involutionFrontierStateBlock 12 16 22 model12A.x = degreeTwelveModelAFrontierBlock22 := by
  change ((compatibleInvolutionFrontierStates 12 model12A.x).drop 352).take 16 = _
  rw [show 352 = 342 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_342]
  rfl

def degreeTwelveModelAFrontierBlock23 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState368,
    degreeTwelveModelAFrontierState369,
    degreeTwelveModelAFrontierState370,
    degreeTwelveModelAFrontierState371,
    degreeTwelveModelAFrontierState372,
    degreeTwelveModelAFrontierState373,
    degreeTwelveModelAFrontierState374,
    degreeTwelveModelAFrontierState375,
    degreeTwelveModelAFrontierState376,
    degreeTwelveModelAFrontierState377,
    degreeTwelveModelAFrontierState378,
    degreeTwelveModelAFrontierState379,
    degreeTwelveModelAFrontierState380,
    degreeTwelveModelAFrontierState381,
    degreeTwelveModelAFrontierState382,
    degreeTwelveModelAFrontierState383
  ]

theorem degreeTwelve_modelA_frontierBlock_data_23 :
    involutionFrontierStateBlock 12 16 23 model12A.x = degreeTwelveModelAFrontierBlock23 := by
  change ((compatibleInvolutionFrontierStates 12 model12A.x).drop 368).take 16 = _
  rw [show 368 = 342 + 26 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_342]
  rfl

def degreeTwelveModelAFrontierBlock24 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState384,
    degreeTwelveModelAFrontierState385,
    degreeTwelveModelAFrontierState386,
    degreeTwelveModelAFrontierState387,
    degreeTwelveModelAFrontierState388,
    degreeTwelveModelAFrontierState389,
    degreeTwelveModelAFrontierState390,
    degreeTwelveModelAFrontierState391,
    degreeTwelveModelAFrontierState392,
    degreeTwelveModelAFrontierState393,
    degreeTwelveModelAFrontierState394,
    degreeTwelveModelAFrontierState395,
    degreeTwelveModelAFrontierState396,
    degreeTwelveModelAFrontierState397,
    degreeTwelveModelAFrontierState398,
    degreeTwelveModelAFrontierState399
  ]

theorem degreeTwelve_modelA_frontierBlock_data_24 :
    involutionFrontierStateBlock 12 16 24 model12A.x = degreeTwelveModelAFrontierBlock24 := by
  change ((compatibleInvolutionFrontierStates 12 model12A.x).drop 384).take 16 = _
  rw [show 384 = 382 + 2 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_382]
  rfl

def degreeTwelveModelAFrontierBlock25 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState400,
    degreeTwelveModelAFrontierState401,
    degreeTwelveModelAFrontierState402,
    degreeTwelveModelAFrontierState403,
    degreeTwelveModelAFrontierState404,
    degreeTwelveModelAFrontierState405,
    degreeTwelveModelAFrontierState406,
    degreeTwelveModelAFrontierState407,
    degreeTwelveModelAFrontierState408,
    degreeTwelveModelAFrontierState409,
    degreeTwelveModelAFrontierState410,
    degreeTwelveModelAFrontierState411,
    degreeTwelveModelAFrontierState412,
    degreeTwelveModelAFrontierState413,
    degreeTwelveModelAFrontierState414,
    degreeTwelveModelAFrontierState415
  ]

theorem degreeTwelve_modelA_frontierBlock_data_25 :
    involutionFrontierStateBlock 12 16 25 model12A.x = degreeTwelveModelAFrontierBlock25 := by
  change ((compatibleInvolutionFrontierStates 12 model12A.x).drop 400).take 16 = _
  rw [show 400 = 382 + 18 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_382]
  rfl

def degreeTwelveModelAFrontierBlock26 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState416,
    degreeTwelveModelAFrontierState417,
    degreeTwelveModelAFrontierState418,
    degreeTwelveModelAFrontierState419,
    degreeTwelveModelAFrontierState420,
    degreeTwelveModelAFrontierState421,
    degreeTwelveModelAFrontierState422,
    degreeTwelveModelAFrontierState423,
    degreeTwelveModelAFrontierState424,
    degreeTwelveModelAFrontierState425,
    degreeTwelveModelAFrontierState426,
    degreeTwelveModelAFrontierState427,
    degreeTwelveModelAFrontierState428,
    degreeTwelveModelAFrontierState429,
    degreeTwelveModelAFrontierState430,
    degreeTwelveModelAFrontierState431
  ]

theorem degreeTwelve_modelA_frontierBlock_data_26 :
    involutionFrontierStateBlock 12 16 26 model12A.x = degreeTwelveModelAFrontierBlock26 := by
  change ((compatibleInvolutionFrontierStates 12 model12A.x).drop 416).take 16 = _
  rw [show 416 = 402 + 14 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_402]
  rfl

def degreeTwelveModelAFrontierBlock27 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState432,
    degreeTwelveModelAFrontierState433,
    degreeTwelveModelAFrontierState434,
    degreeTwelveModelAFrontierState435,
    degreeTwelveModelAFrontierState436,
    degreeTwelveModelAFrontierState437,
    degreeTwelveModelAFrontierState438,
    degreeTwelveModelAFrontierState439,
    degreeTwelveModelAFrontierState440,
    degreeTwelveModelAFrontierState441,
    degreeTwelveModelAFrontierState442,
    degreeTwelveModelAFrontierState443,
    degreeTwelveModelAFrontierState444,
    degreeTwelveModelAFrontierState445,
    degreeTwelveModelAFrontierState446,
    degreeTwelveModelAFrontierState447
  ]

theorem degreeTwelve_modelA_frontierBlock_data_27 :
    involutionFrontierStateBlock 12 16 27 model12A.x = degreeTwelveModelAFrontierBlock27 := by
  change ((compatibleInvolutionFrontierStates 12 model12A.x).drop 432).take 16 = _
  rw [show 432 = 422 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_422]
  rfl

def degreeTwelveModelAFrontierBlock28 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState448,
    degreeTwelveModelAFrontierState449,
    degreeTwelveModelAFrontierState450,
    degreeTwelveModelAFrontierState451,
    degreeTwelveModelAFrontierState452,
    degreeTwelveModelAFrontierState453,
    degreeTwelveModelAFrontierState454,
    degreeTwelveModelAFrontierState455,
    degreeTwelveModelAFrontierState456,
    degreeTwelveModelAFrontierState457,
    degreeTwelveModelAFrontierState458,
    degreeTwelveModelAFrontierState459,
    degreeTwelveModelAFrontierState460,
    degreeTwelveModelAFrontierState461,
    degreeTwelveModelAFrontierState462,
    degreeTwelveModelAFrontierState463
  ]

theorem degreeTwelve_modelA_frontierBlock_data_28 :
    involutionFrontierStateBlock 12 16 28 model12A.x = degreeTwelveModelAFrontierBlock28 := by
  change ((compatibleInvolutionFrontierStates 12 model12A.x).drop 448).take 16 = _
  rw [show 448 = 442 + 6 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_442]
  rfl

def degreeTwelveModelAFrontierBlock29 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState464,
    degreeTwelveModelAFrontierState465,
    degreeTwelveModelAFrontierState466,
    degreeTwelveModelAFrontierState467,
    degreeTwelveModelAFrontierState468,
    degreeTwelveModelAFrontierState469,
    degreeTwelveModelAFrontierState470,
    degreeTwelveModelAFrontierState471,
    degreeTwelveModelAFrontierState472,
    degreeTwelveModelAFrontierState473,
    degreeTwelveModelAFrontierState474,
    degreeTwelveModelAFrontierState475,
    degreeTwelveModelAFrontierState476,
    degreeTwelveModelAFrontierState477,
    degreeTwelveModelAFrontierState478,
    degreeTwelveModelAFrontierState479
  ]

theorem degreeTwelve_modelA_frontierBlock_data_29 :
    involutionFrontierStateBlock 12 16 29 model12A.x = degreeTwelveModelAFrontierBlock29 := by
  change ((compatibleInvolutionFrontierStates 12 model12A.x).drop 464).take 16 = _
  rw [show 464 = 462 + 2 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_462]
  rfl

def degreeTwelveModelAFrontierBlock30 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState480,
    degreeTwelveModelAFrontierState481,
    degreeTwelveModelAFrontierState482,
    degreeTwelveModelAFrontierState483,
    degreeTwelveModelAFrontierState484,
    degreeTwelveModelAFrontierState485,
    degreeTwelveModelAFrontierState486,
    degreeTwelveModelAFrontierState487,
    degreeTwelveModelAFrontierState488,
    degreeTwelveModelAFrontierState489,
    degreeTwelveModelAFrontierState490,
    degreeTwelveModelAFrontierState491,
    degreeTwelveModelAFrontierState492,
    degreeTwelveModelAFrontierState493,
    degreeTwelveModelAFrontierState494,
    degreeTwelveModelAFrontierState495
  ]

theorem degreeTwelve_modelA_frontierBlock_data_30 :
    involutionFrontierStateBlock 12 16 30 model12A.x = degreeTwelveModelAFrontierBlock30 := by
  change ((compatibleInvolutionFrontierStates 12 model12A.x).drop 480).take 16 = _
  rw [show 480 = 462 + 18 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_462]
  rfl

def degreeTwelveModelAFrontierBlock31 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState496,
    degreeTwelveModelAFrontierState497,
    degreeTwelveModelAFrontierState498,
    degreeTwelveModelAFrontierState499,
    degreeTwelveModelAFrontierState500,
    degreeTwelveModelAFrontierState501,
    degreeTwelveModelAFrontierState502,
    degreeTwelveModelAFrontierState503,
    degreeTwelveModelAFrontierState504,
    degreeTwelveModelAFrontierState505,
    degreeTwelveModelAFrontierState506,
    degreeTwelveModelAFrontierState507,
    degreeTwelveModelAFrontierState508,
    degreeTwelveModelAFrontierState509,
    degreeTwelveModelAFrontierState510,
    degreeTwelveModelAFrontierState511
  ]

theorem degreeTwelve_modelA_frontierBlock_data_31 :
    involutionFrontierStateBlock 12 16 31 model12A.x = degreeTwelveModelAFrontierBlock31 := by
  change ((compatibleInvolutionFrontierStates 12 model12A.x).drop 496).take 16 = _
  rw [show 496 = 482 + 14 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_482]
  rfl

def degreeTwelveModelAFrontierBlock32 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState512,
    degreeTwelveModelAFrontierState513,
    degreeTwelveModelAFrontierState514,
    degreeTwelveModelAFrontierState515,
    degreeTwelveModelAFrontierState516,
    degreeTwelveModelAFrontierState517,
    degreeTwelveModelAFrontierState518,
    degreeTwelveModelAFrontierState519,
    degreeTwelveModelAFrontierState520,
    degreeTwelveModelAFrontierState521,
    degreeTwelveModelAFrontierState522,
    degreeTwelveModelAFrontierState523,
    degreeTwelveModelAFrontierState524,
    degreeTwelveModelAFrontierState525,
    degreeTwelveModelAFrontierState526,
    degreeTwelveModelAFrontierState527
  ]

theorem degreeTwelve_modelA_frontierBlock_data_32 :
    involutionFrontierStateBlock 12 16 32 model12A.x = degreeTwelveModelAFrontierBlock32 := by
  change ((compatibleInvolutionFrontierStates 12 model12A.x).drop 512).take 16 = _
  rw [show 512 = 502 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_502]
  rfl

def degreeTwelveModelAFrontierBlock33 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState528,
    degreeTwelveModelAFrontierState529,
    degreeTwelveModelAFrontierState530,
    degreeTwelveModelAFrontierState531,
    degreeTwelveModelAFrontierState532,
    degreeTwelveModelAFrontierState533,
    degreeTwelveModelAFrontierState534,
    degreeTwelveModelAFrontierState535,
    degreeTwelveModelAFrontierState536,
    degreeTwelveModelAFrontierState537,
    degreeTwelveModelAFrontierState538,
    degreeTwelveModelAFrontierState539,
    degreeTwelveModelAFrontierState540,
    degreeTwelveModelAFrontierState541,
    degreeTwelveModelAFrontierState542,
    degreeTwelveModelAFrontierState543
  ]

theorem degreeTwelve_modelA_frontierBlock_data_33 :
    involutionFrontierStateBlock 12 16 33 model12A.x = degreeTwelveModelAFrontierBlock33 := by
  change ((compatibleInvolutionFrontierStates 12 model12A.x).drop 528).take 16 = _
  rw [show 528 = 502 + 26 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_502]
  rfl

def degreeTwelveModelAFrontierBlock34 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState544,
    degreeTwelveModelAFrontierState545,
    degreeTwelveModelAFrontierState546,
    degreeTwelveModelAFrontierState547,
    degreeTwelveModelAFrontierState548,
    degreeTwelveModelAFrontierState549,
    degreeTwelveModelAFrontierState550,
    degreeTwelveModelAFrontierState551,
    degreeTwelveModelAFrontierState552,
    degreeTwelveModelAFrontierState553,
    degreeTwelveModelAFrontierState554,
    degreeTwelveModelAFrontierState555,
    degreeTwelveModelAFrontierState556,
    degreeTwelveModelAFrontierState557,
    degreeTwelveModelAFrontierState558,
    degreeTwelveModelAFrontierState559
  ]

theorem degreeTwelve_modelA_frontierBlock_data_34 :
    involutionFrontierStateBlock 12 16 34 model12A.x = degreeTwelveModelAFrontierBlock34 := by
  change ((compatibleInvolutionFrontierStates 12 model12A.x).drop 544).take 16 = _
  rw [show 544 = 542 + 2 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_542]
  rfl

def degreeTwelveModelAFrontierBlock35 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState560,
    degreeTwelveModelAFrontierState561,
    degreeTwelveModelAFrontierState562,
    degreeTwelveModelAFrontierState563,
    degreeTwelveModelAFrontierState564,
    degreeTwelveModelAFrontierState565,
    degreeTwelveModelAFrontierState566,
    degreeTwelveModelAFrontierState567,
    degreeTwelveModelAFrontierState568,
    degreeTwelveModelAFrontierState569,
    degreeTwelveModelAFrontierState570,
    degreeTwelveModelAFrontierState571,
    degreeTwelveModelAFrontierState572,
    degreeTwelveModelAFrontierState573,
    degreeTwelveModelAFrontierState574,
    degreeTwelveModelAFrontierState575
  ]

theorem degreeTwelve_modelA_frontierBlock_data_35 :
    involutionFrontierStateBlock 12 16 35 model12A.x = degreeTwelveModelAFrontierBlock35 := by
  change ((compatibleInvolutionFrontierStates 12 model12A.x).drop 560).take 16 = _
  rw [show 560 = 542 + 18 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_542]
  rfl

def degreeTwelveModelAFrontierBlock36 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState576,
    degreeTwelveModelAFrontierState577,
    degreeTwelveModelAFrontierState578,
    degreeTwelveModelAFrontierState579,
    degreeTwelveModelAFrontierState580,
    degreeTwelveModelAFrontierState581,
    degreeTwelveModelAFrontierState582,
    degreeTwelveModelAFrontierState583,
    degreeTwelveModelAFrontierState584,
    degreeTwelveModelAFrontierState585,
    degreeTwelveModelAFrontierState586,
    degreeTwelveModelAFrontierState587,
    degreeTwelveModelAFrontierState588,
    degreeTwelveModelAFrontierState589,
    degreeTwelveModelAFrontierState590,
    degreeTwelveModelAFrontierState591
  ]

theorem degreeTwelve_modelA_frontierBlock_data_36 :
    involutionFrontierStateBlock 12 16 36 model12A.x = degreeTwelveModelAFrontierBlock36 := by
  change ((compatibleInvolutionFrontierStates 12 model12A.x).drop 576).take 16 = _
  rw [show 576 = 542 + 34 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_542]
  rfl

def degreeTwelveModelAFrontierBlock37 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState592,
    degreeTwelveModelAFrontierState593,
    degreeTwelveModelAFrontierState594,
    degreeTwelveModelAFrontierState595,
    degreeTwelveModelAFrontierState596,
    degreeTwelveModelAFrontierState597,
    degreeTwelveModelAFrontierState598,
    degreeTwelveModelAFrontierState599,
    degreeTwelveModelAFrontierState600,
    degreeTwelveModelAFrontierState601,
    degreeTwelveModelAFrontierState602,
    degreeTwelveModelAFrontierState603,
    degreeTwelveModelAFrontierState604,
    degreeTwelveModelAFrontierState605,
    degreeTwelveModelAFrontierState606,
    degreeTwelveModelAFrontierState607
  ]

theorem degreeTwelve_modelA_frontierBlock_data_37 :
    involutionFrontierStateBlock 12 16 37 model12A.x = degreeTwelveModelAFrontierBlock37 := by
  change ((compatibleInvolutionFrontierStates 12 model12A.x).drop 592).take 16 = _
  rw [show 592 = 582 + 10 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_582]
  rfl

def degreeTwelveModelAFrontierBlock38 :
    List (InvolutionFrontierState 12) :=
  [
    degreeTwelveModelAFrontierState608,
    degreeTwelveModelAFrontierState609,
    degreeTwelveModelAFrontierState610,
    degreeTwelveModelAFrontierState611,
    degreeTwelveModelAFrontierState612,
    degreeTwelveModelAFrontierState613,
    degreeTwelveModelAFrontierState614,
    degreeTwelveModelAFrontierState615,
    degreeTwelveModelAFrontierState616,
    degreeTwelveModelAFrontierState617,
    degreeTwelveModelAFrontierState618,
    degreeTwelveModelAFrontierState619,
    degreeTwelveModelAFrontierState620,
    degreeTwelveModelAFrontierState621
  ]

theorem degreeTwelve_modelA_frontierBlock_data_38 :
    involutionFrontierStateTail 12 16 38 model12A.x = degreeTwelveModelAFrontierBlock38 := by
  change (compatibleInvolutionFrontierStates 12 model12A.x).drop 608 = _
  rw [show 608 = 582 + 26 by omega, ← List.drop_drop,
    degreeTwelve_modelA_frontier_drop_582]
  rfl

def degreeTwelveModelAFrontierBlocks :
    Fin 39 → List (InvolutionFrontierState 12) :=
  ![
    degreeTwelveModelAFrontierBlock00,
    degreeTwelveModelAFrontierBlock01,
    degreeTwelveModelAFrontierBlock02,
    degreeTwelveModelAFrontierBlock03,
    degreeTwelveModelAFrontierBlock04,
    degreeTwelveModelAFrontierBlock05,
    degreeTwelveModelAFrontierBlock06,
    degreeTwelveModelAFrontierBlock07,
    degreeTwelveModelAFrontierBlock08,
    degreeTwelveModelAFrontierBlock09,
    degreeTwelveModelAFrontierBlock10,
    degreeTwelveModelAFrontierBlock11,
    degreeTwelveModelAFrontierBlock12,
    degreeTwelveModelAFrontierBlock13,
    degreeTwelveModelAFrontierBlock14,
    degreeTwelveModelAFrontierBlock15,
    degreeTwelveModelAFrontierBlock16,
    degreeTwelveModelAFrontierBlock17,
    degreeTwelveModelAFrontierBlock18,
    degreeTwelveModelAFrontierBlock19,
    degreeTwelveModelAFrontierBlock20,
    degreeTwelveModelAFrontierBlock21,
    degreeTwelveModelAFrontierBlock22,
    degreeTwelveModelAFrontierBlock23,
    degreeTwelveModelAFrontierBlock24,
    degreeTwelveModelAFrontierBlock25,
    degreeTwelveModelAFrontierBlock26,
    degreeTwelveModelAFrontierBlock27,
    degreeTwelveModelAFrontierBlock28,
    degreeTwelveModelAFrontierBlock29,
    degreeTwelveModelAFrontierBlock30,
    degreeTwelveModelAFrontierBlock31,
    degreeTwelveModelAFrontierBlock32,
    degreeTwelveModelAFrontierBlock33,
    degreeTwelveModelAFrontierBlock34,
    degreeTwelveModelAFrontierBlock35,
    degreeTwelveModelAFrontierBlock36,
    degreeTwelveModelAFrontierBlock37,
    degreeTwelveModelAFrontierBlock38
  ]

theorem degreeTwelve_modelA_frontierBlocks_cover :
    (List.ofFn degreeTwelveModelAFrontierBlocks).flatten =
      compatibleInvolutionFrontierStates 12 model12A.x := by
  change
    ([
      degreeTwelveModelAFrontierBlock00,
      degreeTwelveModelAFrontierBlock01,
      degreeTwelveModelAFrontierBlock02,
      degreeTwelveModelAFrontierBlock03,
      degreeTwelveModelAFrontierBlock04,
      degreeTwelveModelAFrontierBlock05,
      degreeTwelveModelAFrontierBlock06,
      degreeTwelveModelAFrontierBlock07,
      degreeTwelveModelAFrontierBlock08,
      degreeTwelveModelAFrontierBlock09,
      degreeTwelveModelAFrontierBlock10,
      degreeTwelveModelAFrontierBlock11,
      degreeTwelveModelAFrontierBlock12,
      degreeTwelveModelAFrontierBlock13,
      degreeTwelveModelAFrontierBlock14,
      degreeTwelveModelAFrontierBlock15,
      degreeTwelveModelAFrontierBlock16,
      degreeTwelveModelAFrontierBlock17,
      degreeTwelveModelAFrontierBlock18,
      degreeTwelveModelAFrontierBlock19,
      degreeTwelveModelAFrontierBlock20,
      degreeTwelveModelAFrontierBlock21,
      degreeTwelveModelAFrontierBlock22,
      degreeTwelveModelAFrontierBlock23,
      degreeTwelveModelAFrontierBlock24,
      degreeTwelveModelAFrontierBlock25,
      degreeTwelveModelAFrontierBlock26,
      degreeTwelveModelAFrontierBlock27,
      degreeTwelveModelAFrontierBlock28,
      degreeTwelveModelAFrontierBlock29,
      degreeTwelveModelAFrontierBlock30,
      degreeTwelveModelAFrontierBlock31,
      degreeTwelveModelAFrontierBlock32,
      degreeTwelveModelAFrontierBlock33,
      degreeTwelveModelAFrontierBlock34,
      degreeTwelveModelAFrontierBlock35,
      degreeTwelveModelAFrontierBlock36,
      degreeTwelveModelAFrontierBlock37,
      degreeTwelveModelAFrontierBlock38
    ] : List (List (InvolutionFrontierState 12))).flatten = _
  rw [← degreeTwelve_modelA_frontierBlock_data_0]
  rw [← degreeTwelve_modelA_frontierBlock_data_1]
  rw [← degreeTwelve_modelA_frontierBlock_data_2]
  rw [← degreeTwelve_modelA_frontierBlock_data_3]
  rw [← degreeTwelve_modelA_frontierBlock_data_4]
  rw [← degreeTwelve_modelA_frontierBlock_data_5]
  rw [← degreeTwelve_modelA_frontierBlock_data_6]
  rw [← degreeTwelve_modelA_frontierBlock_data_7]
  rw [← degreeTwelve_modelA_frontierBlock_data_8]
  rw [← degreeTwelve_modelA_frontierBlock_data_9]
  rw [← degreeTwelve_modelA_frontierBlock_data_10]
  rw [← degreeTwelve_modelA_frontierBlock_data_11]
  rw [← degreeTwelve_modelA_frontierBlock_data_12]
  rw [← degreeTwelve_modelA_frontierBlock_data_13]
  rw [← degreeTwelve_modelA_frontierBlock_data_14]
  rw [← degreeTwelve_modelA_frontierBlock_data_15]
  rw [← degreeTwelve_modelA_frontierBlock_data_16]
  rw [← degreeTwelve_modelA_frontierBlock_data_17]
  rw [← degreeTwelve_modelA_frontierBlock_data_18]
  rw [← degreeTwelve_modelA_frontierBlock_data_19]
  rw [← degreeTwelve_modelA_frontierBlock_data_20]
  rw [← degreeTwelve_modelA_frontierBlock_data_21]
  rw [← degreeTwelve_modelA_frontierBlock_data_22]
  rw [← degreeTwelve_modelA_frontierBlock_data_23]
  rw [← degreeTwelve_modelA_frontierBlock_data_24]
  rw [← degreeTwelve_modelA_frontierBlock_data_25]
  rw [← degreeTwelve_modelA_frontierBlock_data_26]
  rw [← degreeTwelve_modelA_frontierBlock_data_27]
  rw [← degreeTwelve_modelA_frontierBlock_data_28]
  rw [← degreeTwelve_modelA_frontierBlock_data_29]
  rw [← degreeTwelve_modelA_frontierBlock_data_30]
  rw [← degreeTwelve_modelA_frontierBlock_data_31]
  rw [← degreeTwelve_modelA_frontierBlock_data_32]
  rw [← degreeTwelve_modelA_frontierBlock_data_33]
  rw [← degreeTwelve_modelA_frontierBlock_data_34]
  rw [← degreeTwelve_modelA_frontierBlock_data_35]
  rw [← degreeTwelve_modelA_frontierBlock_data_36]
  rw [← degreeTwelve_modelA_frontierBlock_data_37]
  rw [← degreeTwelve_modelA_frontierBlock_data_38]
  simpa [List.ofFn_succ] using
    (involutionFrontierStateBlocks_append_tail
      12 16 38 model12A.x)

end

end Submission.Section7LowIndexSearch
