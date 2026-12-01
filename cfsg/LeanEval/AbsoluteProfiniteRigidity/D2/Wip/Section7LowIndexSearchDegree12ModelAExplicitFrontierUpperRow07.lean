module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.APRH.HintCore
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAFlatFrontierData

@[expose] public section

/-! Size-16 upper-grid cells for model A, row 7. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

private theorem degreeTwelve_modelA_explicitUpperCell_7_7_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 4, 4, 4], [1, 4, 4, 4], [1, 4, 4, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_7_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_7_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_7_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_7_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_7_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 4, 4, 1], [4, 4, 4, 1], [4, 4, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_7_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [4, 4, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_7_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_7_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_7_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 4], [1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_7_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 4, 1, 1], [4, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_7_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [4, 4, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_7_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_7_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_7_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 4], [1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_7_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 4, 1, 1], [4, 4, 1, 1], [1, 1, 4, 4], [1, 1, 4, 4]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_7 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock07 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_7_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_7_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_7_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_7_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_7_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_7_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_7_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_7_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_7_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_7_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_7_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_7_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_7_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_7_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_7_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_7_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_8_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock08.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_8_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock08.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_8_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock08.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_8_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock08.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_8_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock08.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_8_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock08.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_8_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock08.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_8_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock08.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_8_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock08.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_8_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock08.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_8_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock08.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_8_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock08.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 4, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_8_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock08.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_8_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock08.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_8_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock08.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_8_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock08.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_8 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock08 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock08_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_8_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_8_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_8_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_8_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_8_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_8_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_8_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_8_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_8_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_8_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_8_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_8_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_8_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_8_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_8_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_8_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_9_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock09.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_9_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock09.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_9_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock09.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_9_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock09.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_9_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock09.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_9_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock09.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_9_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock09.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_9_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock09.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_9_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock09.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_9_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock09.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_9_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock09.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_9_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock09.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_9_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock09.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_9_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock09.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_9_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock09.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_9_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock09.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_9 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock09 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock09_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_9_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_9_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_9_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_9_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_9_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_9_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_9_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_9_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_9_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_9_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_9_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_9_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_9_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_9_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_9_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_9_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_10_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock10.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_10_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock10.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_10_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock10.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_10_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock10.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_10_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock10.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [4, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_10_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock10.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [4, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_10_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock10.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_10_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock10.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_10_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock10.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_10_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock10.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_10_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock10.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_10_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock10.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_10_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock10.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_10_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock10.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_10_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock10.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_10_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock10.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_10 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock10 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock10_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_10_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_10_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_10_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_10_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_10_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_10_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_10_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_10_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_10_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_10_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_10_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_10_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_10_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_10_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_10_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_10_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_11_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock11.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_11_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock11.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_11_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock11.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_11_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock11.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_11_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock11.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_11_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock11.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_11_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock11.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_11_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock11.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_11_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock11.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_11_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock11.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 4, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_11_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock11.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_11_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock11.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_11_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock11.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_11_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock11.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_11_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock11.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_11_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock11.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_11 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock11 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock11_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_11_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_11_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_11_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_11_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_11_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_11_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_11_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_11_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_11_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_11_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_11_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_11_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_11_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_11_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_11_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_11_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_12_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_12_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_12_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_12_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_12_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_12_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_12_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_12_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_12_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_12_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_12_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_12_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_12_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_12_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_12_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_12_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_12 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock12 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock12_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_12_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_12_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_12_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_12_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_12_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_12_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_12_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_12_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_12_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_12_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_12_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_12_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_12_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_12_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_12_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_12_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_13_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock13.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_13_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock13.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_13_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock13.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_13_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock13.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_13_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock13.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_13_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock13.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 4, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_13_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock13.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 4, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_13_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock13.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_13_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock13.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_13_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock13.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_13_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock13.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_13_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock13.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 4, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_13_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock13.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_13_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock13.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_13_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock13.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_13_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock13.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_13 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock13 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock13_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_13_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_13_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_13_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_13_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_13_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_13_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_13_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_13_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_13_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_13_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_13_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_13_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_13_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_13_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_13_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_13_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_14_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock14.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_14_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock14.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_14_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock14.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [4, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_14_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock14.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [4, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_14_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock14.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_14_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock14.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_14_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock14.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_14_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock14.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_14_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock14.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_14_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock14.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_14_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock14.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_14_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock14.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_14_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock14.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_14_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock14.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_14_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock14.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_14_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock14.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_14 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock14 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock14_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_14_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_14_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_14_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_14_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_14_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_14_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_14_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_14_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_14_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_14_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_14_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_14_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_14_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_14_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_14_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_14_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_15_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock15.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_15_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock15.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_15_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock15.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_15_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock15.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_15_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock15.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_15_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock15.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_15_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock15.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_15_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock15.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 4, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_15_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock15.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_15_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock15.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_15_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock15.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_15_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock15.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_15_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock15.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_15_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock15.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_15_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock15.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_15_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock15.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_15 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock15 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock15_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_15_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_15_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_15_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_15_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_15_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_15_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_15_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_15_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_15_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_15_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_15_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_15_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_15_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_15_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_15_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_15_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_16_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock16.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_16_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock16.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_16_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock16.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_16_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock16.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_16_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock16.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 4, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_16_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock16.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_16_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock16.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_16_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock16.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_16_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock16.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_16_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock16.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 4, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_16_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock16.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_16_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock16.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_16_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock16.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_16_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock16.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_16_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock16.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_16_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock16.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_16 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock16 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock16_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_16_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_16_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_16_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_16_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_16_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_16_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_16_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_16_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_16_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_16_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_16_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_16_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_16_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_16_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_16_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_16_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_17_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock17.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_17_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock17.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_17_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock17.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_17_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock17.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_17_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock17.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_17_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock17.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_17_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock17.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [4, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_17_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock17.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [4, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_17_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock17.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_17_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock17.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_17_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock17.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_17_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock17.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_17_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock17.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_17_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock17.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_17_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock17.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_17_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock17.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_17 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock17 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock17_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_17_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_17_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_17_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_17_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_17_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_17_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_17_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_17_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_17_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_17_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_17_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_17_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_17_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_17_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_17_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_17_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_18_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock18.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_18_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock18.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_18_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock18.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_18_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock18.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_18_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock18.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_18_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock18.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_18_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock18.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_18_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock18.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_18_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock18.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_18_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock18.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_18_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock18.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_18_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock18.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 4, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_18_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock18.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_18_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock18.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_18_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock18.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_18_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock18.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_18 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock18 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock18_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_18_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_18_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_18_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_18_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_18_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_18_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_18_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_18_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_18_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_18_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_18_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_18_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_18_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_18_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_18_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_18_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_19_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock19.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_19_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock19.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_19_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock19.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_19_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock19.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_19_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock19.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_19_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock19.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_19_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock19.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_19_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock19.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_19_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock19.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_19_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock19.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_19_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock19.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_19_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock19.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_19_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock19.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_19_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock19.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_19_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock19.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_19_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock19.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_19 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock19 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock19_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_19_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_19_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_19_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_19_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_19_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_19_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_19_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_19_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_19_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_19_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_19_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_19_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_19_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_19_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_19_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_19_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_20_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock20.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_20_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock20.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_20_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock20.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_20_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock20.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_20_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock20.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_20_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock20.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_20_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock20.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_20_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock20.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 4, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_20_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock20.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_20_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock20.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_20_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock20.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_20_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock20.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_20_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock20.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_20_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock20.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_20_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock20.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_20_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock20.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_20 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock20 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock20_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_20_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_20_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_20_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_20_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_20_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_20_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_20_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_20_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_20_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_20_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_20_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_20_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_20_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_20_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_20_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_20_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_21_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock21.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_21_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock21.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_21_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock21.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_21_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock21.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_21_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock21.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 4, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_21_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock21.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_21_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock21.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_21_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock21.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_21_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock21.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_21_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock21.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 4, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_21_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock21.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_21_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock21.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_21_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock21.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_21_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock21.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_21_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock21.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_21_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock21.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_21 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock21 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock21_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_21_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_21_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_21_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_21_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_21_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_21_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_21_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_21_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_21_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_21_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_21_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_21_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_21_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_21_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_21_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_21_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_22_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock22.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [4, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_22_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock22.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [4, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_22_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock22.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_22_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock22.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_22_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock22.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_22_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock22.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_22_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock22.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_22_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock22.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_22_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock22.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_22_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock22.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_22_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock22.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_22_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock22.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_22_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock22.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_22_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock22.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_22_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock22.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_22_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock22.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_22 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock22 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock22_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_22_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_22_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_22_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_22_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_22_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_22_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_22_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_22_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_22_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_22_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_22_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_22_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_22_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_22_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_22_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_22_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_23_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock23.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_23_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock23.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_23_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock23.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_23_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock23.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_23_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock23.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_23_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock23.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 4, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_23_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock23.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 4, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_23_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock23.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_23_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock23.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_23_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock23.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_23_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock23.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_23_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock23.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_23_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock23.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_23_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock23.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_23_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock23.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_23_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock23.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_23 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock23 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock23_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_23_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_23_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_23_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_23_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_23_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_23_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_23_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_23_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_23_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_23_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_23_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_23_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_23_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_23_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_23_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_23_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_24_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock24.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_24_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock24.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_24_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock24.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_24_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock24.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_24_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock24.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_24_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock24.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_24_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock24.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_24_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock24.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_24_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock24.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_24_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock24.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_24_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock24.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_24_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock24.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_24_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock24.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_24_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock24.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_24_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock24.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_24_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock24.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_24 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock24 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock24_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_24_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_24_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_24_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_24_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_24_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_24_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_24_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_24_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_24_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_24_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_24_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_24_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_24_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_24_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_24_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_24_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_25_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_25_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_25_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_25_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_25_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_25_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_25_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_25_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_25_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_25_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_25_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_25_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_25_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_25_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_25_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_25_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_25 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock25 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock25_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_25_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_25_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_25_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_25_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_25_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_25_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_25_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_25_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_25_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_25_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_25_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_25_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_25_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_25_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_25_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_25_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_26_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock26.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_26_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock26.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_26_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock26.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_26_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock26.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_26_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock26.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_26_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock26.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_26_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock26.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_26_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock26.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_26_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock26.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_26_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock26.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_26_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock26.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_26_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock26.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_26_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock26.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_26_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock26.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_26_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock26.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_26_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock26.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_26 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock26 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock26_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_26_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_26_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_26_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_26_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_26_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_26_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_26_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_26_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_26_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_26_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_26_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_26_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_26_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_26_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_26_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_26_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_27_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_27_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_27_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 4], [1, 1, 1, 4], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_27_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [4, 4, 1, 1], [4, 4, 1, 1], [4, 4, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_27_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_27_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_27_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_27_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 4], [1, 1, 4, 4], [1, 1, 4, 4], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_27_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_27_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_27_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_27_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_27_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_27_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_27_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_27_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_27 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock27 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock27_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_27_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_27_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_27_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_27_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_27_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_27_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_27_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_27_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_27_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_27_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_27_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_27_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_27_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_27_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_27_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_27_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_28_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_28_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_28_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_28_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_28_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [4, 1, 1, 1], [4, 1, 1, 1], [1, 4, 4, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_28_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_28_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_28_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_28_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 4, 4, 4], [1, 4, 4, 4], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_28_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_28_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_28_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_28_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_28_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_28_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_28_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 4], [1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_28 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock28 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock28_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_28_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_28_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_28_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_28_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_28_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_28_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_28_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_28_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_28_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_28_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_28_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_28_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_28_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_28_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_28_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_28_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_29_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock29.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_29_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock29.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_29_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock29.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[3, 1, 1, 1], [1, 3, 3, 3], [1, 3, 3, 3], [1, 3, 3, 3]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_29_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock29.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_29_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock29.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_29_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock29.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_29_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock29.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_29_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock29.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[3, 3, 3, 1], [3, 3, 3, 1], [3, 3, 3, 1], [1, 1, 1, 3]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_29_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock29.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [4, 4, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_29_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock29.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_29_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock29.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_29_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock29.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 3], [1, 1, 1, 3], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_29_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock29.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 4, 1, 1], [4, 4, 1, 1], [1, 1, 4, 4], [1, 1, 4, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_29_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock29.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_29_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock29.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_29_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock29.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_29 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock29 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock29_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_29_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_29_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_29_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_29_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_29_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_29_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_29_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_29_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_29_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_29_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_29_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_29_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_29_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_29_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_29_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_29_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_30_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock30.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_30_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock30.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_30_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock30.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_30_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock30.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_30_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock30.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [3, 3, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_30_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock30.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_30_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock30.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_30_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock30.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_30_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock30.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[3, 3, 1, 1], [3, 3, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_30_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock30.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_30_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock30.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_30_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock30.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [3, 1, 1, 1], [1, 3, 3, 3]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_30_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock30.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_30_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock30.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_30_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock30.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_30_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock30.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 3, 3, 3], [1, 3, 3, 3], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_30 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock30 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock30_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_30_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_30_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_30_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_30_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_30_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_30_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_30_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_30_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_30_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_30_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_30_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_30_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_30_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_30_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_30_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_30_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_31_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock31.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_31_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock31.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_31_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock31.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_31_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock31.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_31_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock31.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_31_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock31.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_31_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock31.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_31_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock31.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 4, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_31_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock31.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_31_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock31.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_31_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock31.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_31_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock31.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_31_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock31.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [3, 3, 3, 1], [3, 3, 3, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_31_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock31.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_31_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock31.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_31_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock31.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_31 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock31 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock31_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_31_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_31_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_31_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_31_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_31_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_31_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_31_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_31_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_31_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_31_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_31_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_31_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_31_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_31_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_31_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_31_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_32_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock32.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_32_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock32.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_32_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock32.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_32_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock32.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_32_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock32.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_32_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock32.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_32_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock32.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_32_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock32.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_32_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock32.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_32_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock32.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_32_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock32.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_32_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock32.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_32_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock32.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_32_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock32.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_32_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock32.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_32_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock32.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_32 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock32 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock32_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_32_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_32_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_32_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_32_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_32_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_32_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_32_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_32_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_32_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_32_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_32_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_32_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_32_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_32_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_32_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_32_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_33_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 4, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_33_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_33_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_33_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_33_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_33_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_33_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_33_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_33_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_33_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_33_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_33_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_33_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_33_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_33_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_33_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_33 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock33 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock33_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_33_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_33_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_33_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_33_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_33_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_33_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_33_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_33_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_33_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_33_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_33_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_33_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_33_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_33_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_33_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_33_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_34_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_34_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_34_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_34_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_34_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_34_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_34_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_34_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_34_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_34_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 4, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_34_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_34_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_34_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_34_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_34_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_34_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_34 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock34 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock34_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_34_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_34_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_34_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_34_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_34_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_34_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_34_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_34_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_34_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_34_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_34_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_34_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_34_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_34_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_34_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_34_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_35_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_35_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_35_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 4, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_35_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_35_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_35_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_35_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_35_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_35_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_35_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_35_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_35_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_35_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_35_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_35_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_35_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_35 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock35 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock35_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_35_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_35_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_35_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_35_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_35_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_35_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_35_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_35_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_35_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_35_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_35_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_35_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_35_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_35_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_35_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_35_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_36_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_36_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_36_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_36_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_36_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_36_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_36_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_36_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_36_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_36_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_36_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_36_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 4, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_36_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_36_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_36_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_36_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_36 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock36 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock36_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_36_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_36_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_36_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_36_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_36_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_36_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_36_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_36_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_36_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_36_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_36_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_36_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_36_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_36_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_36_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_36_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_37_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_37_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_37_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_37_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_37_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_37_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_37_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_37_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_37_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_37_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_37_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_37_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_37_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_37_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_37_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_37_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_37 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock37 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock37_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_37_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_37_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_37_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_37_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_37_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_37_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_37_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_37_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_37_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_37_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_37_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_37_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_37_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_37_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_37_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_37_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_7_38_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 4, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_38_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_38_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_38_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1], [1, 1], [1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_38_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 4, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_38_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_38_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_38_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1], [1, 1], [1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_38_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_38_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_38_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_38_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1], [1, 1], [1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_38_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_38_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_38_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_7_38_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock07.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1], [1, 1], [1, 1], [1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_7_38 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock07
      degreeTwelveModelAFrontierBlock38 = true := by
  rw [degreeTwelve_modelA_frontierBlock07_eq_flat, degreeTwelve_modelA_frontierBlock38_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_38_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_38_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_38_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_38_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_38_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_38_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_38_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_38_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_38_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_38_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_7_38_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_7_38_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_7_38_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_38_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_7_38_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_7_38_shard_3_3

theorem degreeTwelve_modelA_explicitUpperRow_7
    (j : Fin 39) (h : 7 ≤ j.val) :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) (degreeTwelveModelAFrontierBlocks ⟨7, by omega⟩)
      (degreeTwelveModelAFrontierBlocks j) = true := by
  fin_cases j
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · exact degreeTwelve_modelA_explicitUpperCell_7_7
  · exact degreeTwelve_modelA_explicitUpperCell_7_8
  · exact degreeTwelve_modelA_explicitUpperCell_7_9
  · exact degreeTwelve_modelA_explicitUpperCell_7_10
  · exact degreeTwelve_modelA_explicitUpperCell_7_11
  · exact degreeTwelve_modelA_explicitUpperCell_7_12
  · exact degreeTwelve_modelA_explicitUpperCell_7_13
  · exact degreeTwelve_modelA_explicitUpperCell_7_14
  · exact degreeTwelve_modelA_explicitUpperCell_7_15
  · exact degreeTwelve_modelA_explicitUpperCell_7_16
  · exact degreeTwelve_modelA_explicitUpperCell_7_17
  · exact degreeTwelve_modelA_explicitUpperCell_7_18
  · exact degreeTwelve_modelA_explicitUpperCell_7_19
  · exact degreeTwelve_modelA_explicitUpperCell_7_20
  · exact degreeTwelve_modelA_explicitUpperCell_7_21
  · exact degreeTwelve_modelA_explicitUpperCell_7_22
  · exact degreeTwelve_modelA_explicitUpperCell_7_23
  · exact degreeTwelve_modelA_explicitUpperCell_7_24
  · exact degreeTwelve_modelA_explicitUpperCell_7_25
  · exact degreeTwelve_modelA_explicitUpperCell_7_26
  · exact degreeTwelve_modelA_explicitUpperCell_7_27
  · exact degreeTwelve_modelA_explicitUpperCell_7_28
  · exact degreeTwelve_modelA_explicitUpperCell_7_29
  · exact degreeTwelve_modelA_explicitUpperCell_7_30
  · exact degreeTwelve_modelA_explicitUpperCell_7_31
  · exact degreeTwelve_modelA_explicitUpperCell_7_32
  · exact degreeTwelve_modelA_explicitUpperCell_7_33
  · exact degreeTwelve_modelA_explicitUpperCell_7_34
  · exact degreeTwelve_modelA_explicitUpperCell_7_35
  · exact degreeTwelve_modelA_explicitUpperCell_7_36
  · exact degreeTwelve_modelA_explicitUpperCell_7_37
  · exact degreeTwelve_modelA_explicitUpperCell_7_38

end

end Submission.Section7LowIndexSearch
