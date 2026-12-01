module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.APRH.HintCore
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAFlatFrontierData

@[expose] public section

/-! Size-16 upper-grid cells for model A, row 12. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

private theorem degreeTwelve_modelA_explicitUpperCell_12_12_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_12_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 4, 4], [1, 4, 1, 4], [1, 4, 4, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_12_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_12_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_12_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 4, 4], [1, 4, 1, 4], [1, 4, 4, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_12_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_12_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_12_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_12_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_12_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_12_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_12_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 4, 4], [1, 4, 1, 4], [1, 4, 4, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_12_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_12_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_12_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 4, 4], [1, 4, 1, 4], [1, 4, 4, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_12_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_12_12 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock12
      degreeTwelveModelAFrontierBlock12 = true := by
  rw [degreeTwelve_modelA_frontierBlock12_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_12_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_12_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_12_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_12_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_12_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_12_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_12_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_12_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_12_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_12_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_12_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_12_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_12_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_12_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_12_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_12_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_12_13_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock13.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_13_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock13.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_13_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock13.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_13_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock13.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [1, 4, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_13_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock13.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_13_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock13.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_13_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock13.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [1, 4, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_13_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock13.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_13_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock13.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 4, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_13_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock13.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 4, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_13_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock13.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_13_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock13.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [1, 4, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_13_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock13.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 4, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_13_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock13.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 4, 1, 1], [1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_13_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock13.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [1, 4, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_13_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock13.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_12_13 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock12
      degreeTwelveModelAFrontierBlock13 = true := by
  rw [degreeTwelve_modelA_frontierBlock12_eq_flat, degreeTwelve_modelA_frontierBlock13_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_13_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_13_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_13_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_13_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_13_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_13_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_13_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_13_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_13_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_13_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_13_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_13_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_13_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_13_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_13_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_13_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_12_14_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock14.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_14_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock14.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 4, 4, 4], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_14_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock14.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 4, 4], [1, 4, 1, 4], [1, 4, 4, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_14_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock14.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 171, 1, 1], [1, 1, 177, 1], [1, 1, 1, 183]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_14_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock14.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_14_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock14.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_14_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock14.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 9, 1, 1], [1, 1, 15, 1], [1, 1, 1, 21]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_14_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock14.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_14_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock14.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_14_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock14.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 4, 4, 4], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_14_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock14.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_14_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock14.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_14_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock14.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_14_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock14.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_14_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock14.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_14_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock14.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_12_14 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock12
      degreeTwelveModelAFrontierBlock14 = true := by
  rw [degreeTwelve_modelA_frontierBlock12_eq_flat, degreeTwelve_modelA_frontierBlock14_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_14_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_14_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_14_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_14_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_14_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_14_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_14_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_14_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_14_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_14_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_14_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_14_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_14_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_14_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_14_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_14_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_12_15_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock15.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_15_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock15.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_15_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock15.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_15_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock15.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_15_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock15.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_15_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock15.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_15_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock15.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_15_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock15.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_15_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock15.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 4, 4], [1, 4, 1, 4], [1, 4, 4, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_15_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock15.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 189, 1, 1], [1, 1, 195, 1], [1, 1, 1, 201]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_15_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock15.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 4, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_15_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock15.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 4, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_15_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock15.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 27, 1, 1], [1, 1, 33, 1], [1, 1, 1, 39]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_15_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock15.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_15_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock15.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_15_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock15.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_12_15 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock12
      degreeTwelveModelAFrontierBlock15 = true := by
  rw [degreeTwelve_modelA_frontierBlock12_eq_flat, degreeTwelve_modelA_frontierBlock15_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_15_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_15_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_15_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_15_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_15_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_15_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_15_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_15_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_15_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_15_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_15_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_15_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_15_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_15_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_15_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_15_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_12_16_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock16.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_16_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock16.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_16_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock16.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_16_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock16.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_16_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock16.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_16_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock16.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [1, 4, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_16_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock16.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_16_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock16.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_16_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock16.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_16_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock16.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_16_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock16.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_16_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock16.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_16_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock16.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_16_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock16.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4, 1, 1, 1], [1, 4, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_16_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock16.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_16_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock16.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_12_16 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock12
      degreeTwelveModelAFrontierBlock16 = true := by
  rw [degreeTwelve_modelA_frontierBlock12_eq_flat, degreeTwelve_modelA_frontierBlock16_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_16_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_16_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_16_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_16_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_16_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_16_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_16_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_16_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_16_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_16_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_16_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_16_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_16_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_16_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_16_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_16_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_12_17_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock17.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_17_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock17.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_17_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock17.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_17_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock17.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_17_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock17.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_17_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock17.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_17_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock17.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_17_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock17.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_17_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock17.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_17_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock17.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_17_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock17.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_17_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock17.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_17_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock17.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_17_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock17.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_17_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock17.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_17_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock17.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_12_17 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock12
      degreeTwelveModelAFrontierBlock17 = true := by
  rw [degreeTwelve_modelA_frontierBlock12_eq_flat, degreeTwelve_modelA_frontierBlock17_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_17_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_17_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_17_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_17_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_17_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_17_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_17_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_17_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_17_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_17_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_17_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_17_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_17_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_17_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_17_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_17_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_12_18_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock18.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_18_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock18.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_18_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock18.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_18_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock18.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_18_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock18.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_18_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock18.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_18_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock18.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_18_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock18.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_18_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock18.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_18_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock18.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_18_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock18.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_18_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock18.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_18_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock18.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_18_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock18.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_18_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock18.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_18_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock18.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_12_18 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock12
      degreeTwelveModelAFrontierBlock18 = true := by
  rw [degreeTwelve_modelA_frontierBlock12_eq_flat, degreeTwelve_modelA_frontierBlock18_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_18_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_18_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_18_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_18_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_18_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_18_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_18_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_18_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_18_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_18_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_18_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_18_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_18_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_18_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_18_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_18_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_12_19_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock19.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_19_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock19.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_19_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock19.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_19_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock19.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_19_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock19.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_19_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock19.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_19_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock19.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_19_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock19.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_19_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock19.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_19_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock19.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_19_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock19.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_19_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock19.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_19_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock19.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_19_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock19.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_19_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock19.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_19_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock19.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_12_19 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock12
      degreeTwelveModelAFrontierBlock19 = true := by
  rw [degreeTwelve_modelA_frontierBlock12_eq_flat, degreeTwelve_modelA_frontierBlock19_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_19_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_19_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_19_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_19_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_19_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_19_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_19_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_19_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_19_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_19_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_19_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_19_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_19_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_19_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_19_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_19_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_12_20_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock20.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_20_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock20.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_20_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock20.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_20_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock20.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_20_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock20.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_20_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock20.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_20_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock20.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_20_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock20.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_20_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock20.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_20_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock20.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_20_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock20.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_20_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock20.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_20_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock20.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_20_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock20.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_20_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock20.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_20_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock20.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_12_20 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock12
      degreeTwelveModelAFrontierBlock20 = true := by
  rw [degreeTwelve_modelA_frontierBlock12_eq_flat, degreeTwelve_modelA_frontierBlock20_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_20_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_20_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_20_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_20_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_20_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_20_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_20_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_20_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_20_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_20_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_20_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_20_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_20_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_20_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_20_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_20_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_12_21_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock21.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_21_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock21.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_21_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock21.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_21_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock21.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_21_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock21.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_21_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock21.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_21_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock21.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_21_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock21.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_21_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock21.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_21_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock21.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_21_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock21.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_21_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock21.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_21_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock21.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_21_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock21.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_21_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock21.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_21_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock21.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_12_21 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock12
      degreeTwelveModelAFrontierBlock21 = true := by
  rw [degreeTwelve_modelA_frontierBlock12_eq_flat, degreeTwelve_modelA_frontierBlock21_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_21_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_21_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_21_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_21_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_21_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_21_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_21_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_21_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_21_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_21_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_21_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_21_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_21_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_21_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_21_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_21_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_12_22_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock22.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_22_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock22.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_22_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock22.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_22_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock22.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_22_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock22.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_22_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock22.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_22_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock22.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_22_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock22.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_22_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock22.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_22_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock22.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_22_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock22.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_22_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock22.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_22_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock22.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_22_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock22.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_22_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock22.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_22_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock22.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_12_22 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock12
      degreeTwelveModelAFrontierBlock22 = true := by
  rw [degreeTwelve_modelA_frontierBlock12_eq_flat, degreeTwelve_modelA_frontierBlock22_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_22_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_22_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_22_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_22_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_22_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_22_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_22_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_22_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_22_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_22_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_22_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_22_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_22_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_22_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_22_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_22_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_12_23_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock23.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_23_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock23.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_23_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock23.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_23_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock23.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_23_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock23.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_23_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock23.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_23_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock23.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_23_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock23.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_23_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock23.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_23_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock23.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_23_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock23.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_23_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock23.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_23_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock23.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_23_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock23.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_23_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock23.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_23_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock23.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_12_23 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock12
      degreeTwelveModelAFrontierBlock23 = true := by
  rw [degreeTwelve_modelA_frontierBlock12_eq_flat, degreeTwelve_modelA_frontierBlock23_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_23_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_23_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_23_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_23_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_23_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_23_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_23_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_23_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_23_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_23_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_23_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_23_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_23_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_23_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_23_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_23_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_12_24_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock24.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_24_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock24.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_24_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock24.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_24_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock24.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_24_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock24.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_24_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock24.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_24_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock24.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_24_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock24.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_24_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock24.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_24_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock24.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_24_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock24.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_24_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock24.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_24_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock24.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_24_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock24.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_24_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock24.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_24_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock24.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_12_24 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock12
      degreeTwelveModelAFrontierBlock24 = true := by
  rw [degreeTwelve_modelA_frontierBlock12_eq_flat, degreeTwelve_modelA_frontierBlock24_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_24_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_24_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_24_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_24_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_24_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_24_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_24_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_24_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_24_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_24_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_24_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_24_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_24_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_24_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_24_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_24_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_12_25_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_25_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_25_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_25_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_25_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_25_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_25_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_25_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_25_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_25_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_25_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_25_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_25_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_25_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock25.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_25_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_25_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock25.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_12_25 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock12
      degreeTwelveModelAFrontierBlock25 = true := by
  rw [degreeTwelve_modelA_frontierBlock12_eq_flat, degreeTwelve_modelA_frontierBlock25_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_25_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_25_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_25_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_25_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_25_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_25_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_25_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_25_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_25_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_25_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_25_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_25_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_25_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_25_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_25_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_25_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_12_26_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock26.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_26_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock26.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_26_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock26.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_26_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock26.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_26_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock26.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_26_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock26.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_26_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock26.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_26_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock26.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_26_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock26.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_26_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock26.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_26_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock26.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_26_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock26.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_26_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock26.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_26_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock26.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_26_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock26.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_26_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock26.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_12_26 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock12
      degreeTwelveModelAFrontierBlock26 = true := by
  rw [degreeTwelve_modelA_frontierBlock12_eq_flat, degreeTwelve_modelA_frontierBlock26_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_26_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_26_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_26_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_26_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_26_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_26_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_26_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_26_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_26_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_26_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_26_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_26_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_26_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_26_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_26_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_26_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_12_27_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_27_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_27_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_27_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 4, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_27_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_27_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_27_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_27_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 4, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_27_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_27_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_27_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_27_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_27_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_27_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_27_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_27_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_12_27 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock12
      degreeTwelveModelAFrontierBlock27 = true := by
  rw [degreeTwelve_modelA_frontierBlock12_eq_flat, degreeTwelve_modelA_frontierBlock27_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_27_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_27_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_27_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_27_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_27_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_27_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_27_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_27_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_27_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_27_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_27_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_27_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_27_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_27_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_27_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_27_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_12_28_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_28_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_28_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_28_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_28_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_28_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_28_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_28_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_28_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_28_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_28_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_28_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_28_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_28_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_28_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_28_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_12_28 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock12
      degreeTwelveModelAFrontierBlock28 = true := by
  rw [degreeTwelve_modelA_frontierBlock12_eq_flat, degreeTwelve_modelA_frontierBlock28_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_28_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_28_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_28_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_28_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_28_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_28_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_28_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_28_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_28_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_28_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_28_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_28_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_28_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_28_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_28_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_28_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_12_29_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock29.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 4, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_29_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock29.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_29_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock29.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_29_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock29.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_29_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock29.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 4, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_29_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock29.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_29_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock29.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_29_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock29.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_29_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock29.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_29_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock29.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_29_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock29.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_29_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock29.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_29_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock29.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_29_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock29.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_29_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock29.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_29_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock29.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_12_29 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock12
      degreeTwelveModelAFrontierBlock29 = true := by
  rw [degreeTwelve_modelA_frontierBlock12_eq_flat, degreeTwelve_modelA_frontierBlock29_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_29_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_29_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_29_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_29_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_29_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_29_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_29_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_29_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_29_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_29_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_29_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_29_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_29_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_29_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_29_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_29_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_12_30_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock30.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_30_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock30.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 4, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_30_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock30.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_30_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock30.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_30_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock30.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_30_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock30.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 4, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_30_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock30.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_30_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock30.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_30_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock30.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_30_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock30.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_30_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock30.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_30_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock30.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_30_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock30.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_30_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock30.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_30_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock30.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_30_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock30.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_12_30 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock12
      degreeTwelveModelAFrontierBlock30 = true := by
  rw [degreeTwelve_modelA_frontierBlock12_eq_flat, degreeTwelve_modelA_frontierBlock30_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_30_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_30_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_30_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_30_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_30_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_30_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_30_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_30_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_30_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_30_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_30_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_30_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_30_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_30_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_30_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_30_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_12_31_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock31.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_31_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock31.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_31_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock31.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_31_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock31.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_31_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock31.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_31_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock31.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_31_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock31.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_31_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock31.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_31_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock31.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_31_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock31.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_31_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock31.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_31_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock31.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_31_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock31.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_31_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock31.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_31_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock31.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_31_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock31.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_12_31 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock12
      degreeTwelveModelAFrontierBlock31 = true := by
  rw [degreeTwelve_modelA_frontierBlock12_eq_flat, degreeTwelve_modelA_frontierBlock31_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_31_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_31_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_31_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_31_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_31_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_31_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_31_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_31_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_31_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_31_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_31_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_31_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_31_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_31_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_31_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_31_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_12_32_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock32.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_32_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock32.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_32_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock32.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_32_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock32.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_32_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock32.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_32_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock32.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_32_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock32.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_32_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock32.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_32_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock32.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_32_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock32.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_32_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock32.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_32_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock32.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_32_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock32.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_32_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock32.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_32_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock32.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_32_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock32.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_12_32 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock12
      degreeTwelveModelAFrontierBlock32 = true := by
  rw [degreeTwelve_modelA_frontierBlock12_eq_flat, degreeTwelve_modelA_frontierBlock32_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_32_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_32_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_32_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_32_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_32_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_32_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_32_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_32_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_32_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_32_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_32_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_32_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_32_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_32_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_32_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_32_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_12_33_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_33_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_33_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_33_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_33_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_33_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_33_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_33_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_33_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_33_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_33_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_33_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_33_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_33_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_33_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_33_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock33.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_12_33 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock12
      degreeTwelveModelAFrontierBlock33 = true := by
  rw [degreeTwelve_modelA_frontierBlock12_eq_flat, degreeTwelve_modelA_frontierBlock33_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_33_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_33_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_33_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_33_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_33_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_33_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_33_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_33_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_33_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_33_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_33_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_33_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_33_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_33_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_33_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_33_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_12_34_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_34_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_34_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_34_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_34_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_34_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_34_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_34_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_34_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_34_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_34_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_34_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_34_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_34_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_34_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_34_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock34.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_12_34 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock12
      degreeTwelveModelAFrontierBlock34 = true := by
  rw [degreeTwelve_modelA_frontierBlock12_eq_flat, degreeTwelve_modelA_frontierBlock34_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_34_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_34_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_34_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_34_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_34_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_34_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_34_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_34_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_34_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_34_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_34_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_34_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_34_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_34_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_34_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_34_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_12_35_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_35_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_35_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_35_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_35_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_35_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_35_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_35_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_35_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_35_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_35_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_35_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_35_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_35_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_35_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_35_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock35.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_12_35 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock12
      degreeTwelveModelAFrontierBlock35 = true := by
  rw [degreeTwelve_modelA_frontierBlock12_eq_flat, degreeTwelve_modelA_frontierBlock35_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_35_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_35_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_35_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_35_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_35_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_35_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_35_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_35_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_35_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_35_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_35_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_35_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_35_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_35_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_35_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_35_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_12_36_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_36_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_36_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_36_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_36_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_36_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_36_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_36_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_36_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_36_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_36_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_36_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_36_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_36_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_36_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_36_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock36.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_12_36 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock12
      degreeTwelveModelAFrontierBlock36 = true := by
  rw [degreeTwelve_modelA_frontierBlock12_eq_flat, degreeTwelve_modelA_frontierBlock36_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_36_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_36_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_36_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_36_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_36_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_36_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_36_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_36_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_36_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_36_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_36_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_36_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_36_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_36_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_36_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_36_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_12_37_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_37_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_37_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_37_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_37_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_37_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_37_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_37_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_37_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_37_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_37_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_37_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_37_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_37_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_37_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_37_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock37.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[4, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_12_37 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock12
      degreeTwelveModelAFrontierBlock37 = true := by
  rw [degreeTwelve_modelA_frontierBlock12_eq_flat, degreeTwelve_modelA_frontierBlock37_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_37_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_37_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_37_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_37_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_37_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_37_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_37_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_37_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_37_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_37_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_37_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_37_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_37_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_37_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_37_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_37_shard_3_3

private theorem degreeTwelve_modelA_explicitUpperCell_12_38_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_38_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_38_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_38_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1], [1, 1], [1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_38_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_38_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_38_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_38_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.take 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1], [1, 1], [1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_38_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_38_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_38_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_38_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).take 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1], [1, 1], [1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_38_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_38_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.take 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_38_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).take 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelA_explicitUpperCell_12_38_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0)
      ((degreeTwelveModelAFlatFrontierBlock12.drop 8).drop 4)
      ((degreeTwelveModelAFlatFrontierBlock38.drop 8).drop 4) = true :=
  explicitOutcomeA_of_hints _ _ _
    [[1, 1], [1, 1], [1, 1], [1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelA_explicitUpperCell_12_38 :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) degreeTwelveModelAFrontierBlock12
      degreeTwelveModelAFrontierBlock38 = true := by
  rw [degreeTwelve_modelA_frontierBlock12_eq_flat, degreeTwelve_modelA_frontierBlock38_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_38_shard_0_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_38_shard_0_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_38_shard_1_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_38_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_38_shard_0_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_38_shard_0_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_38_shard_1_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_38_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_38_shard_2_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_38_shard_2_1
    · exact degreeTwelve_modelA_explicitUpperCell_12_38_shard_3_0
    · exact degreeTwelve_modelA_explicitUpperCell_12_38_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelA_explicitUpperCell_12_38_shard_2_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_38_shard_2_3
    · exact degreeTwelve_modelA_explicitUpperCell_12_38_shard_3_2
    · exact degreeTwelve_modelA_explicitUpperCell_12_38_shard_3_3

theorem degreeTwelve_modelA_explicitUpperRow_12
    (j : Fin 39) (h : 12 ≤ j.val) :
    checkNormalFormTerminalStatesExplicitOutcome model12A.x
      (checkedOutcomeDegreeTwelveA 0) (degreeTwelveModelAFrontierBlocks ⟨12, by omega⟩)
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
  · exact degreeTwelve_modelA_explicitUpperCell_12_12
  · exact degreeTwelve_modelA_explicitUpperCell_12_13
  · exact degreeTwelve_modelA_explicitUpperCell_12_14
  · exact degreeTwelve_modelA_explicitUpperCell_12_15
  · exact degreeTwelve_modelA_explicitUpperCell_12_16
  · exact degreeTwelve_modelA_explicitUpperCell_12_17
  · exact degreeTwelve_modelA_explicitUpperCell_12_18
  · exact degreeTwelve_modelA_explicitUpperCell_12_19
  · exact degreeTwelve_modelA_explicitUpperCell_12_20
  · exact degreeTwelve_modelA_explicitUpperCell_12_21
  · exact degreeTwelve_modelA_explicitUpperCell_12_22
  · exact degreeTwelve_modelA_explicitUpperCell_12_23
  · exact degreeTwelve_modelA_explicitUpperCell_12_24
  · exact degreeTwelve_modelA_explicitUpperCell_12_25
  · exact degreeTwelve_modelA_explicitUpperCell_12_26
  · exact degreeTwelve_modelA_explicitUpperCell_12_27
  · exact degreeTwelve_modelA_explicitUpperCell_12_28
  · exact degreeTwelve_modelA_explicitUpperCell_12_29
  · exact degreeTwelve_modelA_explicitUpperCell_12_30
  · exact degreeTwelve_modelA_explicitUpperCell_12_31
  · exact degreeTwelve_modelA_explicitUpperCell_12_32
  · exact degreeTwelve_modelA_explicitUpperCell_12_33
  · exact degreeTwelve_modelA_explicitUpperCell_12_34
  · exact degreeTwelve_modelA_explicitUpperCell_12_35
  · exact degreeTwelve_modelA_explicitUpperCell_12_36
  · exact degreeTwelve_modelA_explicitUpperCell_12_37
  · exact degreeTwelve_modelA_explicitUpperCell_12_38

end

end Submission.Section7LowIndexSearch
