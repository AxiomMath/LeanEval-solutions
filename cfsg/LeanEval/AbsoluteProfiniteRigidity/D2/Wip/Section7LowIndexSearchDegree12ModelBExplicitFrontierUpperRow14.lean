module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.APRH.HintCore
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBFlatFrontierData

@[expose] public section

/-! Size-16 upper-grid cells for model B, row 14. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

private theorem degreeTwelve_modelB_explicitUpperCell_14_14_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[2045, 3989, 1, 4097], [5930, 2042, 1, 1], [1, 1, 2041, 3985], [6043, 1, 5935, 2047]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_14_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 6041, 1], [4094, 1, 1, 6038], [5929, 4093, 1, 1], [3991, 1, 4099, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_14_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_14_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_14_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 6040, 3988, 5932], [1, 1, 6036, 1], [4098, 1, 1, 6042], [1, 4095, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_14_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[2044, 1, 1, 4096], [1, 2040, 3984, 5928], [1, 5934, 2046, 3990], [6039, 3987, 5931, 2043]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_14_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_14_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_14_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_14_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_14_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[4, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_14_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [4, 1, 1, 4], [1, 1, 4, 1], [1, 4, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_14_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_14_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_14_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 4, 1, 1], [1, 1, 1, 4], [1, 1, 4, 1], [1, 4, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_14_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[4, 1, 1, 4], [1, 4, 1, 1], [1, 1, 4, 1], [4, 1, 1, 4]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_14_14 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock14
      degreeTwelveModelBFrontierBlock14 = true := by
  rw [degreeTwelve_modelB_frontierBlock14_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_14_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_14_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_14_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_14_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_14_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_14_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_14_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_14_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_14_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_14_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_14_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_14_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_14_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_14_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_14_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_14_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_14_15_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock15.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 11177, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_15_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock15.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[11178, 1, 10887, 1], [1, 1, 1, 10804], [1, 1, 1, 1], [1, 1, 1, 10886]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_15_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock15.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 5355, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_15_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock15.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_15_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock15.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 11179], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_15_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock15.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 10803, 1, 1], [1, 1, 1, 1], [1, 10888, 1, 1], [1, 1, 10802, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_15_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock15.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 5354, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_15_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock15.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_15_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock15.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 4, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_15_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock15.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_15_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock15.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_15_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock15.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_15_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock15.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [4, 1, 1, 1], [1, 4, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_15_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock15.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_15_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock15.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_15_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock15.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_14_15 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock14
      degreeTwelveModelBFrontierBlock15 = true := by
  rw [degreeTwelve_modelB_frontierBlock14_eq_flat, degreeTwelve_modelB_frontierBlock15_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_15_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_15_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_15_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_15_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_15_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_15_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_15_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_15_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_15_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_15_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_15_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_15_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_15_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_15_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_15_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_15_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_14_16_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock16.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_16_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock16.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 8618, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_16_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock16.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 8252, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_16_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock16.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_16_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock16.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_16_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock16.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 8253]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_16_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock16.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 8620, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_16_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock16.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 8254, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_16_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock16.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_16_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock16.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_16_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock16.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_16_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock16.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_16_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock16.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_16_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock16.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_16_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock16.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_16_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock16.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_14_16 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock14
      degreeTwelveModelBFrontierBlock16 = true := by
  rw [degreeTwelve_modelB_frontierBlock14_eq_flat, degreeTwelve_modelB_frontierBlock16_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_16_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_16_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_16_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_16_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_16_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_16_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_16_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_16_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_16_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_16_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_16_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_16_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_16_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_16_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_16_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_16_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_14_17_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock17.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_17_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock17.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_17_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock17.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 11175, 1], [1, 1, 1, 10800], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_17_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock17.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 5353, 1], [10893, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 5352]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_17_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock17.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_17_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock17.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_17_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock17.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[11174, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 11176, 1, 10894]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_17_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock17.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 10892, 1, 1], [10799, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_17_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock17.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_17_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock17.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_17_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock17.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_17_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock17.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_17_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock17.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_17_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock17.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_17_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock17.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_17_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock17.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_14_17 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock14
      degreeTwelveModelBFrontierBlock17 = true := by
  rw [degreeTwelve_modelB_frontierBlock14_eq_flat, degreeTwelve_modelB_frontierBlock17_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_17_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_17_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_17_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_17_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_17_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_17_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_17_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_17_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_17_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_17_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_17_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_17_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_17_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_17_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_17_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_17_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_14_18_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock18.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_18_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock18.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_18_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock18.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_18_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock18.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [8624, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_18_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock18.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [5351, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_18_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock18.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_18_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock18.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_18_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock18.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 8250, 1, 1], [1, 1, 1, 8626], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_18_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock18.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 3, 1, 1], [1, 1, 3, 1], [1, 1, 1, 3], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_18_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock18.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 3, 1, 1], [1, 1, 1, 3], [3, 1, 3, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_18_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock18.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [3, 1, 1, 1], [1, 1, 3, 1], [1, 3, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_18_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock18.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_18_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock18.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 3, 1], [1, 1, 1, 1], [1, 1, 1, 3], [1, 1, 3, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_18_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock18.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 3, 1, 1], [3, 1, 3, 1], [1, 1, 1, 3], [1, 3, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_18_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock18.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[3, 1, 1, 1], [1, 3, 1, 1], [1, 1, 3, 1], [3, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_18_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock18.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_14_18 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock14
      degreeTwelveModelBFrontierBlock18 = true := by
  rw [degreeTwelve_modelB_frontierBlock14_eq_flat, degreeTwelve_modelB_frontierBlock18_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_18_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_18_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_18_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_18_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_18_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_18_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_18_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_18_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_18_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_18_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_18_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_18_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_18_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_18_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_18_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_18_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_14_19_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 8625, 1], [1, 1, 1, 1], [1, 1, 1, 8251], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_19_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_19_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_19_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 11180, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_19_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_19_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_19_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_19_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 11182], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_19_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_19_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_19_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_19_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_19_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_19_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_19_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_19_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_14_19 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock14
      degreeTwelveModelBFrontierBlock19 = true := by
  rw [degreeTwelve_modelB_frontierBlock14_eq_flat, degreeTwelve_modelB_frontierBlock19_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_19_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_19_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_19_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_19_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_19_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_19_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_19_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_19_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_19_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_19_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_19_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_19_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_19_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_19_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_19_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_19_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_14_20_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock20.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 10798], [1, 1, 1, 1], [1, 1, 1, 10889], [1, 10797, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_20_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock20.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [5359, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_20_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock20.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_20_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock20.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_20_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock20.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 10891, 1, 1], [1, 1, 10796, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_20_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock20.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 5358, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 5357, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_20_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock20.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_20_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock20.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_20_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock20.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_20_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock20.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_20_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock20.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_20_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock20.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_20_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock20.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_20_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock20.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_20_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock20.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_20_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock20.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_14_20 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock14
      degreeTwelveModelBFrontierBlock20 = true := by
  rw [degreeTwelve_modelB_frontierBlock14_eq_flat, degreeTwelve_modelB_frontierBlock20_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_20_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_20_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_20_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_20_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_20_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_20_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_20_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_20_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_20_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_20_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_20_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_20_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_20_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_20_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_20_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_20_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_14_21_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock21.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_21_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock21.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 8255, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_21_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock21.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [8622, 1, 1, 1], [1, 1, 1, 1], [1, 8257, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_21_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock21.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_21_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock21.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 8621, 1], [1, 1, 1, 1], [1, 1, 1, 8256], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_21_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock21.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 8623, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_21_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock21.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_21_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock21.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_21_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock21.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_21_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock21.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_21_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock21.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_21_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock21.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_21_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock21.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_21_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock21.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_21_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock21.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_21_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock21.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_14_21 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock14
      degreeTwelveModelBFrontierBlock21 = true := by
  rw [degreeTwelve_modelB_frontierBlock14_eq_flat, degreeTwelve_modelB_frontierBlock21_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_21_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_21_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_21_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_21_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_21_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_21_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_21_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_21_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_21_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_21_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_21_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_21_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_21_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_21_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_21_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_21_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_14_22_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_22_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 7985, 1], [7982, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_22_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 8277, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_22_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [8280, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_22_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_22_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_22_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 8283], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_22_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 10198, 1, 1], [1, 1, 1, 1], [1, 9930, 1, 1], [1, 1, 9819, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_22_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_22_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_22_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_22_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_22_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_22_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_22_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_22_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_14_22 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock14
      degreeTwelveModelBFrontierBlock22 = true := by
  rw [degreeTwelve_modelB_frontierBlock14_eq_flat, degreeTwelve_modelB_frontierBlock22_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_22_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_22_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_22_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_22_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_22_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_22_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_22_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_22_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_22_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_22_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_22_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_22_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_22_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_22_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_22_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_22_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_14_23_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 7297, 1], [1, 1, 1, 1], [10195, 1, 1, 1], [1, 1, 1, 10201]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_23_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 7303, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_23_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_23_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_23_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 9816, 1, 9924], [1, 1, 1, 1], [9927, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_23_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [9822, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_23_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_23_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_23_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_23_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_23_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_23_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 404, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_23_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_23_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_23_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [386, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_23_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_14_23 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock14
      degreeTwelveModelBFrontierBlock23 = true := by
  rw [degreeTwelve_modelB_frontierBlock14_eq_flat, degreeTwelve_modelB_frontierBlock23_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_23_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_23_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_23_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_23_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_23_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_23_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_23_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_23_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_23_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_23_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_23_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_23_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_23_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_23_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_23_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_23_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_14_24_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_24_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_24_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 7981], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_24_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [7987, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_24_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_24_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_24_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 7984, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_24_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_24_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_24_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_24_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_24_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_24_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_24_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_24_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_24_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_14_24 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock14
      degreeTwelveModelBFrontierBlock24 = true := by
  rw [degreeTwelve_modelB_frontierBlock14_eq_flat, degreeTwelve_modelB_frontierBlock24_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_24_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_24_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_24_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_24_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_24_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_24_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_24_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_24_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_24_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_24_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_24_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_24_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_24_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_24_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_24_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_24_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_14_25_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 9929], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_25_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [9818, 1, 9926, 1], [1, 7299, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_25_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 9821, 1], [1, 1, 1, 1], [1, 1, 1, 1], [7296, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_25_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_25_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 8279, 1], [8276, 1, 1, 1], [1, 8282, 1, 10197]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_25_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 10194, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_25_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 7302], [1, 1, 1, 1], [1, 10200, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_25_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_25_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_25_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_25_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_25_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_25_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_25_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_25_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_25_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_14_25 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock14
      degreeTwelveModelBFrontierBlock25 = true := by
  rw [degreeTwelve_modelB_frontierBlock14_eq_flat, degreeTwelve_modelB_frontierBlock25_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_25_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_25_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_25_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_25_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_25_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_25_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_25_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_25_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_25_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_25_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_25_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_25_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_25_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_25_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_25_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_25_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_14_26_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_26_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_26_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_26_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_26_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_26_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_26_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_26_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_26_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_26_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1], [406, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_26_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_26_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_26_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 397], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_26_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_26_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_26_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_14_26 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock14
      degreeTwelveModelBFrontierBlock26 = true := by
  rw [degreeTwelve_modelB_frontierBlock14_eq_flat, degreeTwelve_modelB_frontierBlock26_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_26_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_26_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_26_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_26_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_26_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_26_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_26_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_26_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_26_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_26_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_26_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_26_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_26_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_26_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_26_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_26_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_14_27_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_27_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 8278, 1], [1, 1, 1, 8284], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_27_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 10196, 1, 1], [1, 1, 1, 1], [1, 9931, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_27_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 10199], [1, 1, 1, 1], [1, 9817, 1, 9925], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_27_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 7980, 1, 1], [1, 1, 7986, 1], [7983, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_27_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_27_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 9820, 1], [1, 1, 1, 7298], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_27_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[9928, 1, 1, 1], [1, 1, 1, 1], [1, 1, 7295, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_27_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_27_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_27_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_27_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_27_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_27_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_27_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_27_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_14_27 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock14
      degreeTwelveModelBFrontierBlock27 = true := by
  rw [degreeTwelve_modelB_frontierBlock14_eq_flat, degreeTwelve_modelB_frontierBlock27_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_27_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_27_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_27_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_27_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_27_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_27_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_27_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_27_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_27_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_27_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_27_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_27_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_27_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_27_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_27_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_27_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_14_28_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [9823, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_28_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_28_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_28_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[], [], [], []]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_28_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 7301, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_28_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_28_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_28_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[], [], [], []]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_28_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_28_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_28_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 405, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_28_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[], [], [], []]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_28_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_28_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [387, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_28_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 396, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_14_28_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[], [], [], []]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_14_28 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock14
      degreeTwelveModelBFrontierBlock28 = true := by
  rw [degreeTwelve_modelB_frontierBlock14_eq_flat, degreeTwelve_modelB_frontierBlock28_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_28_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_28_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_28_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_28_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_28_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_28_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_28_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_28_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_28_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_28_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_14_28_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_14_28_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_14_28_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_28_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_14_28_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_14_28_shard_3_3

theorem degreeTwelve_modelB_explicitUpperRow_14
    (j : Fin 29) (h : 14 ≤ j.val) :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) (degreeTwelveModelBFrontierBlocks ⟨14, by omega⟩)
      (degreeTwelveModelBFrontierBlocks j) = true := by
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
  · exact degreeTwelve_modelB_explicitUpperCell_14_14
  · exact degreeTwelve_modelB_explicitUpperCell_14_15
  · exact degreeTwelve_modelB_explicitUpperCell_14_16
  · exact degreeTwelve_modelB_explicitUpperCell_14_17
  · exact degreeTwelve_modelB_explicitUpperCell_14_18
  · exact degreeTwelve_modelB_explicitUpperCell_14_19
  · exact degreeTwelve_modelB_explicitUpperCell_14_20
  · exact degreeTwelve_modelB_explicitUpperCell_14_21
  · exact degreeTwelve_modelB_explicitUpperCell_14_22
  · exact degreeTwelve_modelB_explicitUpperCell_14_23
  · exact degreeTwelve_modelB_explicitUpperCell_14_24
  · exact degreeTwelve_modelB_explicitUpperCell_14_25
  · exact degreeTwelve_modelB_explicitUpperCell_14_26
  · exact degreeTwelve_modelB_explicitUpperCell_14_27
  · exact degreeTwelve_modelB_explicitUpperCell_14_28

end

end Submission.Section7LowIndexSearch
