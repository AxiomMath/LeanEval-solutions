module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.APRH.HintCore
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBFlatFrontierData

@[expose] public section

/-! Size-16 upper-grid cells for model B, row 8. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[4, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [4, 1, 1, 4], [1, 1, 4, 1], [1, 4, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 4, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 4, 1, 1], [1, 1, 1, 4], [1, 1, 4, 1], [1, 4, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[4, 1, 1, 4], [1, 4, 1, 1], [1, 1, 4, 1], [4, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [4, 1, 1, 1], [1, 4, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 4], [1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_2_2_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[4, 1], [1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_2_2_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_2_2_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_2_2_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1949, 3893], [5839, 1951]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_2_2_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_2_2_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_2_2_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_2_2_sub_1_1

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_2_3_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_2_3_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_2_3_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[5837, 4163], [3895, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_2_3_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [4165, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_2_3_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_2_3_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_2_3_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_2_3_sub_1_1

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_3_2_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_3_2_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[3894, 5838], [6113, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_3_2_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_3_2_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 6115], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_3_2_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_3_2_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_3_2_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_3_2_sub_1_1

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_3_3_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1950, 1], [1, 1955]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_3_3_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 4164], [3899, 5843]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_3_3_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 5845], [6114, 3900]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_3_3_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1957, 3901], [5844, 1956]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_8_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_3_3_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_3_3_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_3_3_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_3_3_sub_1_1

theorem degreeTwelve_modelB_explicitUpperCell_8_8 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock08
      degreeTwelveModelBFrontierBlock08 = true := by
  rw [degreeTwelve_modelB_frontierBlock08_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_8_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_8_9_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock09.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_9_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock09.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_9_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock09.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_9_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock09.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_9_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock09.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_9_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock09.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_9_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock09.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_9_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock09.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_9_shard_2_0_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock09.take 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_9_shard_2_0_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock09.take 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_9_shard_2_0_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock09.take 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[6107, 1], [1, 6109]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_9_shard_2_0_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock09.take 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_9_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock09.take 8).take 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_9_shard_2_0_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_9_shard_2_0_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_9_shard_2_0_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_9_shard_2_0_sub_1_1

private theorem degreeTwelve_modelB_explicitUpperCell_8_9_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock09.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_9_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock09.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_9_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock09.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_9_shard_3_0_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock09.take 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [4169, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_9_shard_3_0_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock09.take 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[6108, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_9_shard_3_0_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock09.take 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 4171], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_9_shard_3_0_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock09.take 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [4170, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_9_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock09.take 8).take 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_9_shard_3_0_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_9_shard_3_0_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_9_shard_3_0_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_9_shard_3_0_sub_1_1

private theorem degreeTwelve_modelB_explicitUpperCell_8_9_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock09.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_9_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock09.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_9_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock09.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_8_9 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock08
      degreeTwelveModelBFrontierBlock09 = true := by
  rw [degreeTwelve_modelB_frontierBlock08_eq_flat, degreeTwelve_modelB_frontierBlock09_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_9_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_9_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_9_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_9_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_9_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_9_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_9_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_9_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_9_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_9_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_9_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_9_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_9_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_9_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_9_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_9_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_8_10_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock10.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_10_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock10.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_10_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock10.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_10_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock10.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_10_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock10.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_10_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock10.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_10_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock10.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_10_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock10.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_10_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock10.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_10_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock10.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_10_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock10.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_10_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock10.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_10_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock10.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_10_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock10.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_10_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock10.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_10_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock10.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_8_10 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock08
      degreeTwelveModelBFrontierBlock10 = true := by
  rw [degreeTwelve_modelB_frontierBlock08_eq_flat, degreeTwelve_modelB_frontierBlock10_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_10_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_10_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_10_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_10_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_10_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_10_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_10_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_10_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_10_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_10_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_10_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_10_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_10_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_10_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_10_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_10_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_8_11_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_11_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_11_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_11_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_11_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_11_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_11_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_11_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_11_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4271, 1, 1, 1], [1, 4273, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_11_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_11_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 7781, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_11_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 7783, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_11_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 4272, 1], [1, 1, 1, 4277], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_11_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock11.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4279, 1, 1, 1], [1, 4278, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_11_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 7787], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_11_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock11.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 7789, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_8_11 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock08
      degreeTwelveModelBFrontierBlock11 = true := by
  rw [degreeTwelve_modelB_frontierBlock08_eq_flat, degreeTwelve_modelB_frontierBlock11_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_11_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_11_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_11_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_11_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_11_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_11_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_11_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_11_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_11_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_11_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_11_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_11_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_11_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_11_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_11_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_11_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_8_12_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock12.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 3, 1], [1, 1, 1, 3], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_12_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock12.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 3, 1], [3, 1, 1, 1], [1, 3, 1, 3]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_12_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock12.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 3, 1, 1], [3, 1, 1, 3], [1, 1, 3, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_12_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock12.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_12_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock12.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 3], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 3]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_12_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock12.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 3, 1], [1, 3, 1, 3], [3, 1, 1, 1], [1, 1, 3, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_12_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock12.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 3, 1, 1], [1, 1, 3, 1], [3, 1, 1, 3], [1, 3, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_12_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock12.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_12_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock12.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_12_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock12.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 3, 1, 3], [3, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_12_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock12.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 3, 1], [3, 1, 1, 3], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_12_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock12.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_12_shard_3_0_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock12.take 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[7782, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_12_shard_3_0_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock12.take 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_12_shard_3_0_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock12.take 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 7788]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_12_shard_3_0_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock12.take 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_12_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock12.take 8).take 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_12_shard_3_0_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_12_shard_3_0_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_12_shard_3_0_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_12_shard_3_0_sub_1_1

private theorem degreeTwelve_modelB_explicitUpperCell_8_12_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock12.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_12_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock12.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_12_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock12.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_8_12 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock08
      degreeTwelveModelBFrontierBlock12 = true := by
  rw [degreeTwelve_modelB_frontierBlock08_eq_flat, degreeTwelve_modelB_frontierBlock12_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_12_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_12_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_12_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_12_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_12_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_12_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_12_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_12_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_12_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_12_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_12_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_12_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_12_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_12_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_12_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_12_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_8_13_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock13.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_13_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock13.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_13_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock13.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_13_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock13.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_13_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock13.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_13_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock13.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_13_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock13.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_13_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock13.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_13_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock13.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_13_shard_2_1_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock13.take 8).drop 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_13_shard_2_1_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock13.take 8).drop 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_13_shard_2_1_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock13.take 8).drop 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_13_shard_2_1_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock13.take 8).drop 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[6215, 1], [1, 6217]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_13_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock13.take 8).drop 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_13_shard_2_1_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_13_shard_2_1_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_13_shard_2_1_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_13_shard_2_1_sub_1_1

private theorem degreeTwelve_modelB_explicitUpperCell_8_13_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock13.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_13_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock13.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 8493]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_13_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock13.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_13_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock13.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_13_shard_3_2_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock13.drop 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[6216, 1], [1, 6221]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_13_shard_3_2_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock13.drop 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_13_shard_3_2_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock13.drop 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_13_shard_3_2_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock13.drop 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[6223, 1], [1, 6222]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_13_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock13.drop 8).take 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_13_shard_3_2_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_13_shard_3_2_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_13_shard_3_2_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_13_shard_3_2_sub_1_1

private theorem degreeTwelve_modelB_explicitUpperCell_8_13_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock13.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_8_13 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock08
      degreeTwelveModelBFrontierBlock13 = true := by
  rw [degreeTwelve_modelB_frontierBlock08_eq_flat, degreeTwelve_modelB_frontierBlock13_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_13_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_13_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_13_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_13_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_13_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_13_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_13_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_13_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_13_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_13_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_13_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_13_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_13_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_13_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_13_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_13_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_8_14_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_14_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_14_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 588], [1, 587, 1, 1], [1, 1, 589, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_14_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_14_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_14_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_14_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_14_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_14_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_14_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 8494, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_14_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_14_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_14_shard_3_0_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_14_shard_3_0_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[8492, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_14_shard_3_0_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[8499, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_14_shard_3_0_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 8498]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_14_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).take 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_14_shard_3_0_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_14_shard_3_0_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_14_shard_3_0_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_14_shard_3_0_sub_1_1

private theorem degreeTwelve_modelB_explicitUpperCell_8_14_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock14.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 8500, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_14_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_14_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock14.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_8_14 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock08
      degreeTwelveModelBFrontierBlock14 = true := by
  rw [degreeTwelve_modelB_frontierBlock08_eq_flat, degreeTwelve_modelB_frontierBlock14_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_14_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_14_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_14_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_14_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_14_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_14_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_14_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_14_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_14_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_14_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_14_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_14_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_14_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_14_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_14_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_14_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_8_15_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock15.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_15_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock15.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_15_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock15.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_15_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock15.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_15_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock15.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_15_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock15.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_15_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock15.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_15_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock15.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_15_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock15.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_15_shard_2_1_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock15.take 8).drop 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_15_shard_2_1_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock15.take 8).drop 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_15_shard_2_1_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock15.take 8).drop 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_15_shard_2_1_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock15.take 8).drop 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[8051, 1], [1, 8053]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_15_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock15.take 8).drop 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_15_shard_2_1_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_15_shard_2_1_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_15_shard_2_1_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_15_shard_2_1_sub_1_1

private theorem degreeTwelve_modelB_explicitUpperCell_8_15_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock15.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_15_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock15.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_15_shard_3_0_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock15.take 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_15_shard_3_0_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock15.take 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_15_shard_3_0_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock15.take 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_15_shard_3_0_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock15.take 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[8351, 1], [1, 8353]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_15_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock15.take 8).take 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_15_shard_3_0_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_15_shard_3_0_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_15_shard_3_0_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_15_shard_3_0_sub_1_1

private theorem degreeTwelve_modelB_explicitUpperCell_8_15_shard_3_1_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock15.take 8).drop 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 8052], [8352, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_15_shard_3_1_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock15.take 8).drop 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_15_shard_3_1_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock15.take 8).drop 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_15_shard_3_1_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock15.take 8).drop 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_15_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock15.take 8).drop 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_15_shard_3_1_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_15_shard_3_1_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_15_shard_3_1_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_15_shard_3_1_sub_1_1

private theorem degreeTwelve_modelB_explicitUpperCell_8_15_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock15.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_15_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock15.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_8_15 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock08
      degreeTwelveModelBFrontierBlock15 = true := by
  rw [degreeTwelve_modelB_frontierBlock08_eq_flat, degreeTwelve_modelB_frontierBlock15_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_15_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_15_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_15_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_15_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_15_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_15_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_15_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_15_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_15_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_15_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_15_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_15_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_15_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_15_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_15_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_15_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_8_16_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock16.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_16_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock16.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_16_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock16.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_16_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock16.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_16_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock16.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_16_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock16.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_16_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock16.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_16_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock16.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_16_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock16.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_16_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock16.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 7401, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_16_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock16.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [7400, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_16_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock16.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 584], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_16_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock16.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_16_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock16.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 10110, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_16_shard_3_2_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock16.drop 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 10109]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_16_shard_3_2_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock16.drop 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 7402], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_16_shard_3_2_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock16.drop 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_16_shard_3_2_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock16.drop 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_16_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock16.drop 8).take 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_16_shard_3_2_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_16_shard_3_2_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_16_shard_3_2_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_16_shard_3_2_sub_1_1

private theorem degreeTwelve_modelB_explicitUpperCell_8_16_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock16.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [10111, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_8_16 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock08
      degreeTwelveModelBFrontierBlock16 = true := by
  rw [degreeTwelve_modelB_frontierBlock08_eq_flat, degreeTwelve_modelB_frontierBlock16_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_16_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_16_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_16_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_16_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_16_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_16_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_16_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_16_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_16_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_16_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_16_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_16_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_16_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_16_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_16_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_16_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_8_17_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock17.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_17_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock17.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_17_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock17.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_17_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock17.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_17_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock17.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[586, 1, 1, 1], [1, 1, 1, 1], [1, 585, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_17_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock17.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_17_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock17.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_17_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock17.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_17_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock17.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_17_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock17.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_17_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock17.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_17_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock17.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_17_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock17.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_17_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock17.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_17_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock17.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 8058]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_17_shard_3_3_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock17.drop 8).drop 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [8057, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_17_shard_3_3_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock17.drop 8).drop 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_17_shard_3_3_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock17.drop 8).drop 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 8059], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_17_shard_3_3_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock17.drop 8).drop 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_17_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock17.drop 8).drop 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_17_shard_3_3_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_17_shard_3_3_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_17_shard_3_3_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_17_shard_3_3_sub_1_1

theorem degreeTwelve_modelB_explicitUpperCell_8_17 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock08
      degreeTwelveModelBFrontierBlock17 = true := by
  rw [degreeTwelve_modelB_frontierBlock08_eq_flat, degreeTwelve_modelB_frontierBlock17_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_17_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_17_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_17_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_17_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_17_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_17_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_17_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_17_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_17_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_17_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_17_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_17_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_17_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_17_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_17_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_17_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_8_18_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock18.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 4, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_18_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock18.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_18_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock18.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_18_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock18.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_18_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock18.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_18_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock18.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_18_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock18.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_18_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock18.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_18_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock18.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_18_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock18.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_18_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock18.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_18_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock18.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [9997, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_18_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock18.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_18_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock18.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_18_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock18.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 7398], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_18_shard_3_3_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock18.drop 8).drop 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 9726], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_18_shard_3_3_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock18.drop 8).drop 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 9996], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_18_shard_3_3_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock18.drop 8).drop 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_18_shard_3_3_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock18.drop 8).drop 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[7397, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_18_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock18.drop 8).drop 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_18_shard_3_3_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_18_shard_3_3_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_18_shard_3_3_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_18_shard_3_3_sub_1_1

theorem degreeTwelve_modelB_explicitUpperCell_8_18 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock08
      degreeTwelveModelBFrontierBlock18 = true := by
  rw [degreeTwelve_modelB_frontierBlock08_eq_flat, degreeTwelve_modelB_frontierBlock18_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_18_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_18_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_18_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_18_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_18_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_18_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_18_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_18_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_18_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_18_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_18_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_18_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_18_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_18_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_18_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_18_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_8_19_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_19_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_19_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_19_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_19_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_19_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 582], [1, 1, 1, 1], [1, 581, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_19_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_19_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_19_shard_2_0_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_19_shard_2_0_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_19_shard_2_0_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[9725, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_19_shard_2_0_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[9995, 1], [1, 9727]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_19_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_19_shard_2_0_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_19_shard_2_0_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_19_shard_2_0_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_19_shard_2_0_sub_1_1

private theorem degreeTwelve_modelB_explicitUpperCell_8_19_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 583, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_19_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_19_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 8354, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_19_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 7399, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_19_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_19_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_19_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 8356], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_8_19 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock08
      degreeTwelveModelBFrontierBlock19 = true := by
  rw [degreeTwelve_modelB_frontierBlock08_eq_flat, degreeTwelve_modelB_frontierBlock19_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_19_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_19_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_19_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_19_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_19_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_19_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_19_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_19_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_19_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_19_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_19_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_19_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_19_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_19_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_19_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_19_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_8_20_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock20.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_20_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock20.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_20_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock20.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_20_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock20.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_20_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock20.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_20_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock20.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_20_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock20.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_20_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock20.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_20_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock20.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [8355, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_20_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock20.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_20_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock20.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_20_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock20.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_20_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock20.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_20_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock20.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_20_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock20.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_20_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock20.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_8_20 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock08
      degreeTwelveModelBFrontierBlock20 = true := by
  rw [degreeTwelve_modelB_frontierBlock08_eq_flat, degreeTwelve_modelB_frontierBlock20_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_20_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_20_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_20_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_20_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_20_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_20_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_20_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_20_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_20_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_20_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_20_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_20_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_20_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_20_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_20_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_20_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_8_21_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock21.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_21_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock21.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_21_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock21.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 502], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_21_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock21.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_21_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock21.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_21_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock21.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_21_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock21.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_21_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock21.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 505, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_21_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock21.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_21_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock21.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 10103, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_21_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock21.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [10105, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_21_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock21.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[508, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_0_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock21.take 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_0_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock21.take 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[10104, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_0_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock21.take 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_0_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock21.take 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[10003, 1], [1, 9732]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock21.take 8).take 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_0_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_0_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_0_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_0_sub_1_1

private theorem degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_1_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock21.take 8).drop 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_1_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock21.take 8).drop 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [9731, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_1_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock21.take 8).drop 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 10002]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_1_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock21.take 8).drop 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock21.take 8).drop 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_1_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_1_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_1_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_1_sub_1_1

private theorem degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_2_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock21.drop 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [10001, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_2_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock21.drop 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_2_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock21.drop 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 9733], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_2_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock21.drop 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock21.drop 8).take 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_2_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_2_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_2_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_2_sub_1_1

private theorem degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock21.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_8_21 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock08
      degreeTwelveModelBFrontierBlock21 = true := by
  rw [degreeTwelve_modelB_frontierBlock08_eq_flat, degreeTwelve_modelB_frontierBlock21_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_21_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_21_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_21_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_21_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_21_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_21_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_21_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_21_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_21_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_21_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_21_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_21_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_21_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [5457, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_2_2_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock22.drop 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_2_2_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock22.drop 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_2_2_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock22.drop 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 11088]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_2_2_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock22.drop 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 10988]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).take 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_2_2_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_2_2_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_2_2_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_2_2_sub_1_1

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_1_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock22.take 8).drop 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 5454]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_1_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock22.take 8).drop 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_1_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock22.take 8).drop 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_1_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock22.take 8).drop 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 11085], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).drop 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_1_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_1_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_1_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_1_sub_1_1

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_2_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock22.drop 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_2_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock22.drop 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_2_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock22.drop 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_2_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock22.drop 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [10711, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).take 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_2_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_2_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_2_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_2_sub_1_1

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_3_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock22.drop 8).drop 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[10714, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_3_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock22.drop 8).drop 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 8717]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_3_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock22.drop 8).drop 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[10985, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_3_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock22.drop 8).drop 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).drop 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_3_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_3_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_3_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_3_sub_1_1

theorem degreeTwelve_modelB_explicitUpperCell_8_22 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock08
      degreeTwelveModelBFrontierBlock22 = true := by
  rw [degreeTwelve_modelB_frontierBlock08_eq_flat, degreeTwelve_modelB_frontierBlock22_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_22_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_8_23_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_23_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_23_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_23_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_23_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_23_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_23_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_23_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_23_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_23_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 8720, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_23_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_23_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_23_shard_3_0_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[8160, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_23_shard_3_0_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_23_shard_3_0_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_23_shard_3_0_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 8166]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_23_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_23_shard_3_0_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_23_shard_3_0_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_23_shard_3_0_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_23_shard_3_0_sub_1_1

private theorem degreeTwelve_modelB_explicitUpperCell_8_23_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_23_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_23_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_8_23 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock08
      degreeTwelveModelBFrontierBlock23 = true := by
  rw [degreeTwelve_modelB_frontierBlock08_eq_flat, degreeTwelve_modelB_frontierBlock23_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_23_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_23_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_23_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_23_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_23_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_23_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_23_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_23_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_23_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_23_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_23_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_23_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_23_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_23_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_23_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_23_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_8_24_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 501, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_24_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_24_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_24_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_24_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 507, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_24_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_24_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_24_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_24_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 504], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_24_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_24_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 5456, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_24_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_24_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_24_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_24_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 5453], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_24_shard_3_3_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock24.drop 8).drop 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_24_shard_3_3_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock24.drop 8).drop 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 11087], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_24_shard_3_3_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock24.drop 8).drop 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 11084]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_24_shard_3_3_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock24.drop 8).drop 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_24_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).drop 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_24_shard_3_3_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_24_shard_3_3_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_24_shard_3_3_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_24_shard_3_3_sub_1_1

theorem degreeTwelve_modelB_explicitUpperCell_8_24 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock08
      degreeTwelveModelBFrontierBlock24 = true := by
  rw [degreeTwelve_modelB_frontierBlock08_eq_flat, degreeTwelve_modelB_frontierBlock24_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_24_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_24_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_24_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_24_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_24_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_24_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_24_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_24_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_24_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_24_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_24_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_24_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_24_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_24_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_24_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_24_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_8_25_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_25_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_25_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_25_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_25_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_25_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_25_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_25_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_25_shard_2_0_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock25.take 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_25_shard_2_0_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock25.take 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_25_shard_2_0_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock25.take 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_25_shard_2_0_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock25.take 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[10713, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_25_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).take 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_25_shard_2_0_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_25_shard_2_0_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_25_shard_2_0_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_25_shard_2_0_sub_1_1

private theorem degreeTwelve_modelB_explicitUpperCell_8_25_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 8159, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_25_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 8722]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_25_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_25_shard_3_0_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock25.take 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 10990], [10710, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_25_shard_3_0_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock25.take 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_25_shard_3_0_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock25.take 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_25_shard_3_0_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock25.take 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [10987, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_25_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).take 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_25_shard_3_0_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_25_shard_3_0_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_25_shard_3_0_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_25_shard_3_0_sub_1_1

private theorem degreeTwelve_modelB_explicitUpperCell_8_25_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 8719, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_25_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 8165, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_25_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_8_25 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock08
      degreeTwelveModelBFrontierBlock25 = true := by
  rw [degreeTwelve_modelB_frontierBlock08_eq_flat, degreeTwelve_modelB_frontierBlock25_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_25_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_25_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_25_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_25_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_25_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_25_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_25_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_25_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_25_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_25_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_25_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_25_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_25_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_25_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_25_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_25_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_8_26_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_26_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 500], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_26_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_26_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_26_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_26_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_26_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 503, 1, 1], [506, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_26_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_26_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_26_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_26_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_26_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_26_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_26_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_26_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_26_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_8_26 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock08
      degreeTwelveModelBFrontierBlock26 = true := by
  rw [degreeTwelve_modelB_frontierBlock08_eq_flat, degreeTwelve_modelB_frontierBlock26_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_26_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_26_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_26_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_26_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_26_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_26_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_26_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_26_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_26_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_26_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_26_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_26_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_26_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_26_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_26_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_26_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_2_1_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_2_1_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_2_1_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 11089], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_2_1_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 10989], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_2_1_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_2_1_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_2_1_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_2_1_sub_1_1

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_2_2_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_2_2_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_2_2_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [10712, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_2_2_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_2_2_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_2_2_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_2_2_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_2_2_sub_1_1

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [8161, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_0_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[5458, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_0_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 11086]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_0_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 5455]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_0_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_0_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_0_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_0_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_0_sub_1_1

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_1_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_1_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_1_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_1_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[10709, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_1_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_1_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_1_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_1_sub_1_1

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_2_sub_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [10986, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_2_sub_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).take 2)
      (((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_2_sub_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4).take 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_2_sub_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      (((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4).drop 2)
      (((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4).drop 2) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1], [1, 8718]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4) = true := by
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 2) (candidateSplit := 2)
  · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_2_sub_0_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_2_sub_0_1
  · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_2_sub_1_0
  · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_2_sub_1_1

private theorem degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 8167], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_8_27 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock08
      degreeTwelveModelBFrontierBlock27 = true := by
  rw [degreeTwelve_modelB_frontierBlock08_eq_flat, degreeTwelve_modelB_frontierBlock27_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_27_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_8_28_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_28_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_28_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_28_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[], [], [], []]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_28_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_28_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_28_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_28_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[], [], [], []]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_28_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_28_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_28_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_28_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[], [], [], []]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_28_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 8721, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_28_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_28_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_8_28_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock08.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[], [], [], []]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_8_28 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock08
      degreeTwelveModelBFrontierBlock28 = true := by
  rw [degreeTwelve_modelB_frontierBlock08_eq_flat, degreeTwelve_modelB_frontierBlock28_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_28_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_28_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_28_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_28_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_28_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_28_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_28_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_28_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_28_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_28_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_8_28_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_8_28_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_8_28_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_28_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_8_28_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_8_28_shard_3_3

theorem degreeTwelve_modelB_explicitUpperRow_8
    (j : Fin 29) (h : 8 ≤ j.val) :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) (degreeTwelveModelBFrontierBlocks ⟨8, by omega⟩)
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
  · exact degreeTwelve_modelB_explicitUpperCell_8_8
  · exact degreeTwelve_modelB_explicitUpperCell_8_9
  · exact degreeTwelve_modelB_explicitUpperCell_8_10
  · exact degreeTwelve_modelB_explicitUpperCell_8_11
  · exact degreeTwelve_modelB_explicitUpperCell_8_12
  · exact degreeTwelve_modelB_explicitUpperCell_8_13
  · exact degreeTwelve_modelB_explicitUpperCell_8_14
  · exact degreeTwelve_modelB_explicitUpperCell_8_15
  · exact degreeTwelve_modelB_explicitUpperCell_8_16
  · exact degreeTwelve_modelB_explicitUpperCell_8_17
  · exact degreeTwelve_modelB_explicitUpperCell_8_18
  · exact degreeTwelve_modelB_explicitUpperCell_8_19
  · exact degreeTwelve_modelB_explicitUpperCell_8_20
  · exact degreeTwelve_modelB_explicitUpperCell_8_21
  · exact degreeTwelve_modelB_explicitUpperCell_8_22
  · exact degreeTwelve_modelB_explicitUpperCell_8_23
  · exact degreeTwelve_modelB_explicitUpperCell_8_24
  · exact degreeTwelve_modelB_explicitUpperCell_8_25
  · exact degreeTwelve_modelB_explicitUpperCell_8_26
  · exact degreeTwelve_modelB_explicitUpperCell_8_27
  · exact degreeTwelve_modelB_explicitUpperCell_8_28

end

end Submission.Section7LowIndexSearch
