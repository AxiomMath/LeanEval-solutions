module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.APRH.HintCore
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAFlatFrontierData

@[expose] public section

/-! Size-16 upper-grid cells for model A, row 33. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

private theorem degreeTwelve_modelA_explicitUpperCell_33_33_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[3, 1, 1, 3], [1, 3, 1, 1], [1, 1, 3, 1], [3, 1, 1, 3]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_33_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 3, 1], [3, 1, 3, 1], [1, 3, 3, 1], [1, 1, 3, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_33_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 3, 1], [1, 1, 3, 1], [1, 1, 3, 1], [1, 1, 3, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_33_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_33_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 3, 1, 1], [1, 1, 3, 1], [3, 3, 3, 3], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_33_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[3, 1, 3, 1], [1, 3, 3, 1], [3, 3, 3, 1], [1, 1, 1, 3]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_33_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 3, 1], [1, 1, 3, 1], [1, 1, 3, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_33_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [3, 3, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_33_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [3, 3, 3, 3], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_33_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [3, 3, 3, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_33_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[3, 1, 1, 3], [1, 3, 1, 3], [1, 1, 3, 1], [3, 3, 1, 3]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_33_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 3, 1, 1], [3, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_33_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_33_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 3], [1, 1, 1, 3], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_33_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 3, 1, 1], [3, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_33_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[3, 1, 1, 1], [1, 3, 1, 1], [1, 1, 3, 1], [1, 1, 1, 3]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_33_33 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock33
      degreeTwelveModelAFrontierBlock33 = true := by
  rw [degreeTwelve_modelA_frontierBlock33_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_33_33_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_33_33_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_33_33_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_33_33_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_33_33_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_33_33_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_33_33_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_33_33_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_33_33_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_33_33_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_33_33_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_33_33_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_33_33_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_33_33_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_33_33_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_33_33_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_33_34_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[3, 1, 1, 1], [1, 1, 3, 1], [1, 1, 3, 1], [3, 1, 3, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_34_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[3, 3, 1, 1], [3, 1, 1, 3], [3, 1, 3, 1], [1, 3, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_34_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_34_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[3, 1, 1, 1], [1, 1, 1, 1], [3, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_34_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[3, 1, 3, 1], [3, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_34_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 3], [3, 1, 3, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_34_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [1, 4, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_34_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[3, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_34_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_34_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_34_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_34_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_34_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [3, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_34_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 3, 3]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_34_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_34_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_33_34 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock33
      degreeTwelveModelAFrontierBlock34 = true := by
  rw [degreeTwelve_modelA_frontierBlock33_eq_flat, degreeTwelve_modelA_frontierBlock34_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_33_34_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_33_34_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_33_34_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_33_34_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_33_34_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_33_34_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_33_34_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_33_34_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_33_34_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_33_34_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_33_34_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_33_34_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_33_34_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_33_34_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_33_34_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_33_34_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_33_35_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_35_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [3, 1, 1, 1], [1, 1, 1, 1], [3, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_35_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[3, 1, 1, 3], [1, 3, 1, 1], [1, 1, 3, 1], [3, 1, 1, 3]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_35_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [3, 1, 1, 1], [1, 3, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_35_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [1, 4, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_35_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [3, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_35_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 3, 1, 1], [1, 1, 3, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_35_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[3, 1, 1, 1], [1, 3, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_35_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_35_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_35_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [3, 3, 3, 3], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_35_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [3, 3, 1, 1], [1, 1, 1, 311]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_35_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_35_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_35_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [3, 1, 1, 3]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_35_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [3, 3, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_33_35 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock33
      degreeTwelveModelAFrontierBlock35 = true := by
  rw [degreeTwelve_modelA_frontierBlock33_eq_flat, degreeTwelve_modelA_frontierBlock35_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_33_35_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_33_35_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_33_35_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_33_35_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_33_35_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_33_35_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_33_35_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_33_35_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_33_35_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_33_35_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_33_35_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_33_35_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_33_35_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_33_35_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_33_35_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_33_35_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_33_36_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 3, 1], [1, 1, 3, 1], [1, 1, 3, 1], [1, 1, 3, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_36_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_36_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[3, 1, 1, 1], [1, 1, 3, 1], [1, 1, 3, 1], [3, 1, 3, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_36_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[3, 3, 1, 1], [3, 1, 1, 3], [3, 1, 3, 1], [1, 3, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_36_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 3, 1], [1, 1, 3, 1], [1, 1, 1, 1], [1, 1, 1, 149]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_36_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_36_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[3, 1, 3, 1], [3, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_36_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 3], [3, 1, 3, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_36_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 3, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_36_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[155, 1, 1, 1], [1, 161, 1, 1], [1, 1, 1, 1], [4, 4, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_36_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_36_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_36_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[317, 1, 1, 4], [1, 323, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_36_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 4, 1, 1], [4, 1, 1, 1], [1, 1, 3, 1], [1, 1, 1, 3]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_36_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_36_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 3, 3]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_33_36 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock33
      degreeTwelveModelAFrontierBlock36 = true := by
  rw [degreeTwelve_modelA_frontierBlock33_eq_flat, degreeTwelve_modelA_frontierBlock36_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_33_36_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_33_36_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_33_36_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_33_36_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_33_36_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_33_36_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_33_36_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_33_36_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_33_36_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_33_36_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_33_36_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_33_36_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_33_36_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_33_36_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_33_36_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_33_36_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_33_37_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_37_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[3, 1, 1, 1], [1, 1, 1, 1], [3, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_37_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_37_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [3, 1, 1, 1], [1, 1, 1, 1], [3, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_37_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_37_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[3, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_37_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_37_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [3, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_37_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [1, 4, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_37_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_37_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [1, 4, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_37_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_37_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_37_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_37_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_37_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_33_37 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock33
      degreeTwelveModelAFrontierBlock37 = true := by
  rw [degreeTwelve_modelA_frontierBlock33_eq_flat, degreeTwelve_modelA_frontierBlock37_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_33_37_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_33_37_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_33_37_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_33_37_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_33_37_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_33_37_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_33_37_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_33_37_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_33_37_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_33_37_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_33_37_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_33_37_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_33_37_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_33_37_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_33_37_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_33_37_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_33_38_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[3, 1, 1, 3], [1, 3, 1, 1], [1, 1, 3, 1], [3, 1, 1, 3]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_38_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [3, 1, 1, 1], [1, 3, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_38_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 3, 1], [1, 1, 3, 1], [1, 1, 3, 1], [1, 1, 3, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_38_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1], [1, 1], [1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_38_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 3, 1, 1], [1, 1, 3, 1], [3, 3, 3, 3], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_38_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[3, 1, 1, 1], [1, 3, 1, 1], [3, 3, 1, 1], [1, 1, 1, 312]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_38_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 3, 1], [1, 1, 3, 1], [1, 1, 3, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_38_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1], [1, 1], [1, 1], [4, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_38_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_38_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_38_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[318, 1, 1, 4], [1, 324, 1, 4], [1, 1, 1, 1], [1, 1, 1, 150]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_38_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 4], [4, 1], [1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_38_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [3, 1, 1, 3]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_38_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [3, 3, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_38_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_33_38_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[156, 1], [1, 162], [1, 1], [1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_33_38 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock33
      degreeTwelveModelAFrontierBlock38 = true := by
  rw [degreeTwelve_modelA_frontierBlock33_eq_flat, degreeTwelve_modelA_frontierBlock38_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_33_38_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_33_38_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_33_38_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_33_38_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_33_38_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_33_38_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_33_38_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_33_38_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_33_38_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_33_38_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_33_38_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_33_38_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_33_38_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_33_38_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_33_38_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_33_38_shard_3_3

theorem degreeTwelve_modelA_explicitUpperRow_33
    (j : Fin 39) (h : 33 ≤ j.val) :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) (degreeTwelveModelAFrontierBlocks ⟨33, by omega⟩)
      (degreeTwelveModelAFrontierBlocks j) = true := by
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
  · exact degreeTwelve_modelA_explicitUpperCell_33_33
  · exact degreeTwelve_modelA_explicitUpperCell_33_34
  · exact degreeTwelve_modelA_explicitUpperCell_33_35
  · exact degreeTwelve_modelA_explicitUpperCell_33_36
  · exact degreeTwelve_modelA_explicitUpperCell_33_37
  · exact degreeTwelve_modelA_explicitUpperCell_33_38

end

end Submission.Section7LowIndexSearch
