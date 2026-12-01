module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.APRH.HintCore
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAFlatFrontierData

@[expose] public section

/-! Size-16 upper-grid cells for model A, row 25. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

private theorem degreeTwelve_modelA_explicitUpperCell_25_25_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 4, 1, 1], [4, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_25_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [4, 4, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_25_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_25_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_25_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 4], [1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_25_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 4, 1, 1], [4, 4, 1, 1], [1, 1, 4, 4], [1, 1, 4, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_25_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_25_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_25_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_25_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 4], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_25_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 4, 4, 4], [1, 4, 4, 4], [1, 4, 4, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_25_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_25_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_25_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_25_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_25_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 4, 4, 4], [1, 4, 4, 4], [1, 4, 4, 4]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_25_25 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock25
      degreeTwelveModelAFrontierBlock25 = true := by
  rw [degreeTwelve_modelA_frontierBlock25_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_25_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_25_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_25_25_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_25_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_25_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_25_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_25_25_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_25_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_25_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_25_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_25_25_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_25_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_25_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_25_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_25_25_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_25_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_25_26_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock26.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_26_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock26.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_26_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock26.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_26_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock26.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 3, 3, 3], [1, 3, 3, 3], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_26_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock26.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_26_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock26.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_26_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock26.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_26_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock26.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_26_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock26.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_26_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock26.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_26_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock26.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_26_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock26.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_26_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock26.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_26_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock26.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_26_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock26.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_26_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock26.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_25_26 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock25
      degreeTwelveModelAFrontierBlock26 = true := by
  rw [degreeTwelve_modelA_frontierBlock25_eq_flat, degreeTwelve_modelA_frontierBlock26_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_26_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_26_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_25_26_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_26_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_26_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_26_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_25_26_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_26_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_26_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_26_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_25_26_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_26_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_26_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_26_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_25_26_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_26_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_25_27_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [3, 1, 1, 1], [1, 3, 3, 3]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_27_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_27_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 4, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_27_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_27_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 3, 3, 3], [1, 3, 3, 3], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_27_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [3, 3, 3, 1], [3, 3, 3, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_27_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 4], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_27_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_27_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_27_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[3, 3, 3, 1], [1, 1, 1, 3], [1, 1, 1, 3], [1, 1, 1, 3]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_27_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [3, 3, 1, 1], [3, 3, 1, 1], [3, 3, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_27_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 4, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_27_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_27_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_27_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_27_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_25_27 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock25
      degreeTwelveModelAFrontierBlock27 = true := by
  rw [degreeTwelve_modelA_frontierBlock25_eq_flat, degreeTwelve_modelA_frontierBlock27_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_27_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_27_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_25_27_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_27_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_27_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_27_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_25_27_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_27_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_27_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_27_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_25_27_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_27_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_27_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_27_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_25_27_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_27_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_25_28_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_28_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_28_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_28_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_28_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_28_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_28_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_28_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_28_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_28_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_28_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_28_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_28_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_28_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_28_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_28_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [1, 4, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_25_28 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock25
      degreeTwelveModelAFrontierBlock28 = true := by
  rw [degreeTwelve_modelA_frontierBlock25_eq_flat, degreeTwelve_modelA_frontierBlock28_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_28_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_28_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_25_28_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_28_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_28_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_28_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_25_28_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_28_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_28_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_28_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_25_28_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_28_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_28_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_28_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_25_28_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_28_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_25_29_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock29.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_29_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock29.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_29_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock29.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_29_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock29.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_29_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock29.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 4, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_29_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock29.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_29_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock29.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_29_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock29.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_29_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock29.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_29_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock29.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_29_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock29.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_29_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock29.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_29_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock29.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_29_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock29.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_29_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock29.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_29_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock29.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_25_29 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock25
      degreeTwelveModelAFrontierBlock29 = true := by
  rw [degreeTwelve_modelA_frontierBlock25_eq_flat, degreeTwelve_modelA_frontierBlock29_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_29_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_29_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_25_29_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_29_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_29_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_29_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_25_29_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_29_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_29_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_29_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_25_29_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_29_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_29_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_29_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_25_29_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_29_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_25_30_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock30.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 4, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_30_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock30.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_30_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock30.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_30_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock30.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_30_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock30.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_30_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock30.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_30_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock30.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_30_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock30.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_30_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock30.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_30_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock30.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [1, 4, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_30_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock30.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_30_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock30.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_30_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock30.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_30_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock30.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_30_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock30.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_30_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock30.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_25_30 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock25
      degreeTwelveModelAFrontierBlock30 = true := by
  rw [degreeTwelve_modelA_frontierBlock25_eq_flat, degreeTwelve_modelA_frontierBlock30_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_30_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_30_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_25_30_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_30_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_30_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_30_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_25_30_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_30_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_30_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_30_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_25_30_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_30_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_30_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_30_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_25_30_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_30_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_25_31_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock31.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_31_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock31.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 4, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_31_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock31.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 4], [1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_31_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock31.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_31_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock31.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_31_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock31.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 4], [1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_31_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock31.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1], [1, 4, 4, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_31_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock31.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_31_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock31.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_31_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock31.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_31_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock31.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 4, 4, 1], [1, 1, 1, 1], [1, 1, 1, 4], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_31_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock31.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_31_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock31.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_31_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock31.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 4], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_31_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock31.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_31_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock31.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_25_31 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock25
      degreeTwelveModelAFrontierBlock31 = true := by
  rw [degreeTwelve_modelA_frontierBlock25_eq_flat, degreeTwelve_modelA_frontierBlock31_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_31_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_31_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_25_31_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_31_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_31_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_31_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_25_31_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_31_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_31_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_31_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_25_31_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_31_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_31_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_31_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_25_31_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_31_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_25_32_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock32.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_32_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock32.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_32_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock32.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_32_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock32.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_32_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock32.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_32_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock32.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_32_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock32.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_32_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock32.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_32_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock32.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_32_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock32.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_32_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock32.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_32_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock32.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_32_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock32.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_32_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock32.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_32_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock32.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_32_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock32.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_25_32 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock25
      degreeTwelveModelAFrontierBlock32 = true := by
  rw [degreeTwelve_modelA_frontierBlock25_eq_flat, degreeTwelve_modelA_frontierBlock32_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_32_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_32_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_25_32_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_32_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_32_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_32_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_25_32_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_32_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_32_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_32_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_25_32_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_32_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_32_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_32_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_25_32_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_32_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_25_33_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_33_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_33_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_33_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_33_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_33_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_33_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_33_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_33_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_33_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_33_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_33_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_33_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_33_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_33_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_33_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 4]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_25_33 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock25
      degreeTwelveModelAFrontierBlock33 = true := by
  rw [degreeTwelve_modelA_frontierBlock25_eq_flat, degreeTwelve_modelA_frontierBlock33_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_33_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_33_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_25_33_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_33_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_33_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_33_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_25_33_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_33_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_33_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_33_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_25_33_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_33_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_33_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_33_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_25_33_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_33_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_25_34_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 4], [1, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_34_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_34_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_34_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_34_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [4, 1, 1, 1], [1, 4, 4, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_34_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_34_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_34_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_34_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 4, 4, 1], [1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_34_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_34_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_34_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_34_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_34_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_34_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_34_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_25_34 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock25
      degreeTwelveModelAFrontierBlock34 = true := by
  rw [degreeTwelve_modelA_frontierBlock25_eq_flat, degreeTwelve_modelA_frontierBlock34_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_34_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_34_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_25_34_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_34_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_34_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_34_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_25_34_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_34_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_34_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_34_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_25_34_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_34_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_34_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_34_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_25_34_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_34_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_25_35_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_35_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_35_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_35_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_35_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_35_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_35_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_35_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_35_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_35_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_35_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_35_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_35_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_35_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_35_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_35_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_25_35 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock25
      degreeTwelveModelAFrontierBlock35 = true := by
  rw [degreeTwelve_modelA_frontierBlock25_eq_flat, degreeTwelve_modelA_frontierBlock35_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_35_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_35_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_25_35_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_35_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_35_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_35_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_25_35_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_35_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_35_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_35_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_25_35_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_35_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_35_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_35_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_25_35_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_35_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_25_36_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_36_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_36_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_36_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_36_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_36_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_36_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 1, 1], [1, 4, 4, 1], [1, 4, 4, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_36_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_36_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_36_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_36_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 4], [1, 1, 1, 4], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_36_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [4, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_36_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_36_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 4], [1, 1, 1, 4], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_36_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [4, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_36_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_25_36 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock25
      degreeTwelveModelAFrontierBlock36 = true := by
  rw [degreeTwelve_modelA_frontierBlock25_eq_flat, degreeTwelve_modelA_frontierBlock36_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_36_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_36_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_25_36_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_36_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_36_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_36_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_25_36_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_36_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_36_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_36_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_25_36_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_36_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_36_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_36_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_25_36_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_36_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_25_37_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_37_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_37_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_37_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_37_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_37_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_37_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_37_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_37_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_37_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_37_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_37_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_37_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_37_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_37_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_37_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_25_37 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock25
      degreeTwelveModelAFrontierBlock37 = true := by
  rw [degreeTwelve_modelA_frontierBlock25_eq_flat, degreeTwelve_modelA_frontierBlock37_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_37_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_37_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_25_37_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_37_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_37_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_37_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_25_37_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_37_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_37_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_37_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_25_37_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_37_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_37_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_37_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_25_37_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_37_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_25_38_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_38_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_38_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_38_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1], [1, 1], [1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_38_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_38_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_38_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_38_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1], [1, 1], [1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_38_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_38_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_38_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_38_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1], [1, 1], [1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_38_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_38_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_38_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_25_38_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1], [1, 1], [1, 1], [1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_25_38 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock25
      degreeTwelveModelAFrontierBlock38 = true := by
  rw [degreeTwelve_modelA_frontierBlock25_eq_flat, degreeTwelve_modelA_frontierBlock38_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_38_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_38_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_25_38_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_38_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_38_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_38_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_25_38_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_38_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_38_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_38_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_25_38_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_25_38_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_25_38_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_38_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_25_38_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_25_38_shard_3_3

theorem degreeTwelve_modelA_explicitUpperRow_25
    (j : Fin 39) (h : 25 ≤ j.val) :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) (degreeTwelveModelAFrontierBlocks ⟨25, by omega⟩)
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
  · exact degreeTwelve_modelA_explicitUpperCell_25_25
  · exact degreeTwelve_modelA_explicitUpperCell_25_26
  · exact degreeTwelve_modelA_explicitUpperCell_25_27
  · exact degreeTwelve_modelA_explicitUpperCell_25_28
  · exact degreeTwelve_modelA_explicitUpperCell_25_29
  · exact degreeTwelve_modelA_explicitUpperCell_25_30
  · exact degreeTwelve_modelA_explicitUpperCell_25_31
  · exact degreeTwelve_modelA_explicitUpperCell_25_32
  · exact degreeTwelve_modelA_explicitUpperCell_25_33
  · exact degreeTwelve_modelA_explicitUpperCell_25_34
  · exact degreeTwelve_modelA_explicitUpperCell_25_35
  · exact degreeTwelve_modelA_explicitUpperCell_25_36
  · exact degreeTwelve_modelA_explicitUpperCell_25_37
  · exact degreeTwelve_modelA_explicitUpperCell_25_38

end

end Submission.Section7LowIndexSearch
