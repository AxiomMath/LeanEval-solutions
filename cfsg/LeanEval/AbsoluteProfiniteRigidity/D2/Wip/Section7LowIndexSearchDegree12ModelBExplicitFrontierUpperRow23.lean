module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.APRH.HintCore
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBFlatFrontierData

@[expose] public section

/-! Size-16 upper-grid cells for model B, row 23. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

private theorem degreeTwelve_modelB_explicitUpperCell_23_23_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[2063, 4304, 6248, 4007], [6266, 2081, 4322, 1], [4313, 6257, 2072, 1], [5948, 1, 1, 2060]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_23_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [4025, 1, 1, 1], [1, 4016, 1, 1], [4301, 6245, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_23_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_23_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_23_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 5966, 1, 6263], [1, 1, 5957, 4310], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_23_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[2078, 4319, 1, 1], [6254, 2069, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_23_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 4, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_23_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 4, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_23_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_23_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 4], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_23_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[4, 1, 1, 1], [1, 4, 1, 4], [1, 1, 4, 1], [1, 4, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_23_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[4, 1, 1, 4], [1, 1, 4, 1], [1, 4, 1, 1], [1, 1, 4, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_23_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_23_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 4], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_23_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 4, 1], [1, 4, 1, 4], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_23_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[4, 1, 1, 4], [1, 4, 1, 1], [1, 1, 4, 1], [4, 1, 1, 4]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_23_23 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock23
      degreeTwelveModelBFrontierBlock23 = true := by
  rw [degreeTwelve_modelB_frontierBlock23_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_23_23_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_23_23_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_23_23_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_23_23_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_23_23_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_23_23_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_23_23_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_23_23_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_23_23_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_23_23_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_23_23_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_23_23_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_23_23_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_23_23_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_23_23_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_23_23_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_23_24_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_24_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_24_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 8189, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_24_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[8192, 1, 1, 1], [1, 1, 1, 8210], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_24_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_24_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_24_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_24_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 8207, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_24_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_24_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_24_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_24_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_24_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_24_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_24_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_24_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_23_24 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock23
      degreeTwelveModelBFrontierBlock24 = true := by
  rw [degreeTwelve_modelB_frontierBlock23_eq_flat, degreeTwelve_modelB_frontierBlock24_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_23_24_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_23_24_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_23_24_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_23_24_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_23_24_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_23_24_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_23_24_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_23_24_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_23_24_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_23_24_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_23_24_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_23_24_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_23_24_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_23_24_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_23_24_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_23_24_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_23_25_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 8201, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_25_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 4115, 1], [1, 1, 1, 4133], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_25_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4124, 1, 1, 1], [1, 4112, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_25_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_25_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [8198, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_25_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_25_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 4130, 1], [1, 1, 1, 4121], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_25_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_25_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_25_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_25_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_25_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_25_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_25_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_25_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_25_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_23_25 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock23
      degreeTwelveModelBFrontierBlock25 = true := by
  rw [degreeTwelve_modelB_frontierBlock23_eq_flat, degreeTwelve_modelB_frontierBlock25_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_23_25_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_23_25_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_23_25_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_23_25_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_23_25_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_23_25_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_23_25_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_23_25_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_23_25_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_23_25_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_23_25_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_23_25_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_23_25_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_23_25_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_23_25_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_23_25_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_23_26_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_26_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_26_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_26_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_26_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_26_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 3, 1], [1, 1, 1, 3]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_26_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 3, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_26_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 3, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_26_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_26_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 3], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_26_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[3, 1, 1, 1], [1, 3, 1, 3], [1, 1, 3, 1], [1, 3, 1, 3]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_26_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[3, 1, 1, 3], [1, 1, 3, 1], [1, 3, 1, 1], [1, 1, 3, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_26_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_26_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 3], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_26_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[3, 1, 1, 1], [1, 1, 3, 1], [1, 3, 1, 3], [3, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_26_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[3, 1, 1, 3], [1, 3, 1, 1], [1, 1, 3, 1], [3, 1, 1, 3]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_23_26 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock23
      degreeTwelveModelBFrontierBlock26 = true := by
  rw [degreeTwelve_modelB_frontierBlock23_eq_flat, degreeTwelve_modelB_frontierBlock26_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_23_26_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_23_26_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_23_26_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_23_26_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_23_26_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_23_26_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_23_26_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_23_26_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_23_26_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_23_26_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_23_26_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_23_26_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_23_26_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_23_26_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_23_26_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_23_26_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_23_27_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 8661, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_27_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 8670], [1, 1, 1, 1], [8652, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_27_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [8667, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_27_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[6059, 1, 1, 1], [1, 6077, 1, 1], [1, 1, 6068, 1], [1, 1, 1, 6056]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_27_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 8658, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_27_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 8649, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_27_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_27_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_27_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_27_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_27_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_27_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_27_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_27_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_27_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_27_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_23_27 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock23
      degreeTwelveModelBFrontierBlock27 = true := by
  rw [degreeTwelve_modelB_frontierBlock23_eq_flat, degreeTwelve_modelB_frontierBlock27_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_23_27_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_23_27_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_23_27_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_23_27_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_23_27_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_23_27_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_23_27_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_23_27_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_23_27_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_23_27_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_23_27_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_23_27_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_23_27_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_23_27_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_23_27_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_23_27_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_23_28_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_28_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_28_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_28_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[], [], [], []]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_28_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[6074, 1, 1, 1], [1, 6065, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_28_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_28_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_28_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[], [], [], []]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_28_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_28_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_28_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_28_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[], [], [], []]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_28_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_28_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_28_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_23_28_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[], [], [], []]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_23_28 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock23
      degreeTwelveModelBFrontierBlock28 = true := by
  rw [degreeTwelve_modelB_frontierBlock23_eq_flat, degreeTwelve_modelB_frontierBlock28_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_23_28_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_23_28_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_23_28_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_23_28_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_23_28_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_23_28_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_23_28_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_23_28_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_23_28_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_23_28_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_23_28_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_23_28_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_23_28_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_23_28_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_23_28_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_23_28_shard_3_3

theorem degreeTwelve_modelB_explicitUpperRow_23
    (j : Fin 29) (h : 23 ≤ j.val) :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) (degreeTwelveModelBFrontierBlocks ⟨23, by omega⟩)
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
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · exact degreeTwelve_modelB_explicitUpperCell_23_23
  · exact degreeTwelve_modelB_explicitUpperCell_23_24
  · exact degreeTwelve_modelB_explicitUpperCell_23_25
  · exact degreeTwelve_modelB_explicitUpperCell_23_26
  · exact degreeTwelve_modelB_explicitUpperCell_23_27
  · exact degreeTwelve_modelB_explicitUpperCell_23_28

end

end Submission.Section7LowIndexSearch
