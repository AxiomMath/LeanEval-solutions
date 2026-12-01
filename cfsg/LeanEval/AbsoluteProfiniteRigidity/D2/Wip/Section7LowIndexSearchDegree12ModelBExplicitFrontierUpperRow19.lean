module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.APRH.HintCore
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBFlatFrontierData

@[expose] public section

/-! Size-16 upper-grid cells for model B, row 19. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

private theorem degreeTwelve_modelB_explicitUpperCell_19_19_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1993, 1, 1, 3937], [1, 1983, 4224, 6168], [1, 6186, 2001, 4242], [5880, 4233, 6177, 1992]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_19_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_19_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_19_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 8112, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_19_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_19_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[4, 1, 1, 1], [1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_19_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [4, 1, 1, 4], [1, 1, 4, 1], [1, 4, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_19_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 4, 1, 1], [4, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_19_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_19_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 4, 1, 1], [1, 1, 1, 4], [1, 1, 4, 1], [1, 4, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_19_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[4, 1, 1, 4], [1, 4, 1, 1], [1, 1, 4, 1], [4, 1, 1, 4]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_19_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [4, 1, 1, 1], [1, 4, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_19_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 8329, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_19_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 4], [1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_19_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 4, 1, 1], [1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_19_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[4, 1, 1, 1], [1, 4, 1, 1], [1, 1, 2087, 4058], [1, 1, 6004, 2089]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_19_19 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock19
      degreeTwelveModelBFrontierBlock19 = true := by
  rw [degreeTwelve_modelB_frontierBlock19_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_19_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_19_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_19_19_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_19_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_19_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_19_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_19_19_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_19_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_19_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_19_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_19_19_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_19_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_19_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_19_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_19_19_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_19_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_19_20_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock20.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 8130, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_20_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock20.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 8122, 1], [1, 1, 1, 1], [1, 1, 1, 1], [8121, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_20_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock20.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_20_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock20.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_20_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock20.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_20_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock20.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_20_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock20.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_20_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock20.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_20_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock20.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_20_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock20.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_20_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock20.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_20_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock20.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_20_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock20.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [6002, 4328, 1, 1], [4060, 1, 4330, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_20_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock20.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [6272, 1, 1, 1], [1, 6274, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_20_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock20.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_20_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock20.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_19_20 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock19
      degreeTwelveModelBFrontierBlock20 = true := by
  rw [degreeTwelve_modelB_frontierBlock19_eq_flat, degreeTwelve_modelB_frontierBlock20_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_20_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_20_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_19_20_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_20_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_20_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_20_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_19_20_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_20_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_20_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_20_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_19_20_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_20_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_20_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_20_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_19_20_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_20_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_19_21_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock21.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_21_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock21.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 4207, 1], [1, 1, 1, 4197], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_21_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock21.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [4215, 1, 1, 1], [1, 4206, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_21_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock21.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_21_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock21.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_21_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock21.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_21_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock21.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_21_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock21.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_21_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock21.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_21_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock21.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_21_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock21.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_21_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock21.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_21_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock21.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_21_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock21.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_21_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock21.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_21_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock21.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_19_21 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock19
      degreeTwelveModelBFrontierBlock21 = true := by
  rw [degreeTwelve_modelB_frontierBlock19_eq_flat, degreeTwelve_modelB_frontierBlock21_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_21_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_21_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_19_21_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_21_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_21_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_21_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_19_21_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_21_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_21_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_21_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_19_21_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_21_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_21_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_21_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_19_21_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_21_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_19_22_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_22_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 10039, 1], [1, 1, 1, 10056], [1, 1, 9777, 1], [10065, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_22_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 10074, 1], [1, 9768, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_22_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [9759, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_22_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_22_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_22_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_22_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_22_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_22_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_22_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_22_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_22_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_22_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_22_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 8546], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_22_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock22.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 10848]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_19_22 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock19
      degreeTwelveModelBFrontierBlock22 = true := by
  rw [degreeTwelve_modelB_frontierBlock19_eq_flat, degreeTwelve_modelB_frontierBlock22_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_22_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_22_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_19_22_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_22_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_22_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_22_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_19_22_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_22_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_22_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_22_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_19_22_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_22_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_22_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_22_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_19_22_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_22_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_19_23_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 8454, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_23_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_23_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_23_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_23_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_23_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_23_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_23_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [407, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_23_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_23_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 389]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_23_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_23_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_23_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 5431], [1, 11138, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_23_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_23_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 398], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_23_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock23.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_19_23 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock19
      degreeTwelveModelBFrontierBlock23 = true := by
  rw [degreeTwelve_modelB_frontierBlock19_eq_flat, degreeTwelve_modelB_frontierBlock23_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_23_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_23_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_19_23_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_23_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_23_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_23_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_19_23_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_23_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_23_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_23_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_19_23_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_23_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_23_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_23_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_19_23_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_23_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_19_24_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_24_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_24_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_24_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 10029], [1, 1, 1, 1], [10038, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_24_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[4, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_24_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_24_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_24_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_24_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_24_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_24_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_24_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_24_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_24_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_24_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_24_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock24.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 7919], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_19_24 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock19
      degreeTwelveModelBFrontierBlock24 = true := by
  rw [degreeTwelve_modelB_frontierBlock19_eq_flat, degreeTwelve_modelB_frontierBlock24_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_24_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_24_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_19_24_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_24_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_24_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_24_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_19_24_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_24_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_24_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_24_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_19_24_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_24_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_24_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_24_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_19_24_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_24_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_19_25_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 7406, 1, 1], [1, 1, 1, 1], [1, 1, 10047, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_25_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 8435, 1], [1, 1, 1, 8453]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_25_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 7825, 1, 1], [8444, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_25_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_25_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_25_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_25_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_25_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_25_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_25_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_25_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_25_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_25_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 8548, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_25_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_25_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [10884, 1, 1, 1], [1, 5430, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_25_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock25.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 391, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_19_25 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock19
      degreeTwelveModelBFrontierBlock25 = true := by
  rw [degreeTwelve_modelB_frontierBlock19_eq_flat, degreeTwelve_modelB_frontierBlock25_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_25_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_25_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_19_25_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_25_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_25_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_25_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_19_25_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_25_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_25_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_25_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_19_25_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_25_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_25_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_25_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_19_25_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_25_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_19_26_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_26_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_26_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_26_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_26_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 409, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_26_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 4, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_26_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_26_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_26_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 400, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_26_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_26_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_26_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_26_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_26_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_26_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_26_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock26.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_19_26 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock19
      degreeTwelveModelBFrontierBlock26 = true := by
  rw [degreeTwelve_modelB_frontierBlock19_eq_flat, degreeTwelve_modelB_frontierBlock26_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_26_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_26_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_19_26_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_26_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_26_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_26_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_19_26_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_26_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_26_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_26_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_19_26_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_26_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_26_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_26_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_19_26_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_26_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_19_27_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[10066, 1, 1, 1], [1, 7426, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_27_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 9769, 1, 1], [1, 1, 1, 1], [7417, 1, 1, 1], [1, 1, 1, 7408]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_27_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_27_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 7824]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_27_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_27_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_27_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_27_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_27_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_27_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_27_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_27_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_27_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_27_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 7921, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_27_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 10849], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_27_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 11139, 1, 1], [1, 1, 10883, 1]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_19_27 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock19
      degreeTwelveModelBFrontierBlock27 = true := by
  rw [degreeTwelve_modelB_frontierBlock19_eq_flat, degreeTwelve_modelB_frontierBlock27_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_27_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_27_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_19_27_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_27_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_27_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_27_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_19_27_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_27_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_27_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_27_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_19_27_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_27_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_27_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_27_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_19_27_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_27_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_19_28_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [7815, 1, 1, 1], [1, 7833, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_28_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_28_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_28_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[], [], [], []]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_28_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_28_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_28_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [408, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_28_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[], [], [], []]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_28_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 390], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_28_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 399], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_28_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_28_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[], [], [], []]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_28_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_28_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_28_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_19_28_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock19.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[], [], [], []]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_19_28 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock19
      degreeTwelveModelBFrontierBlock28 = true := by
  rw [degreeTwelve_modelB_frontierBlock19_eq_flat, degreeTwelve_modelB_frontierBlock28_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_28_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_28_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_19_28_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_28_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_28_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_28_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_19_28_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_28_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_28_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_28_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_19_28_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_19_28_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_19_28_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_28_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_19_28_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_19_28_shard_3_3

theorem degreeTwelve_modelB_explicitUpperRow_19
    (j : Fin 29) (h : 19 ≤ j.val) :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) (degreeTwelveModelBFrontierBlocks ⟨19, by omega⟩)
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
  · exact degreeTwelve_modelB_explicitUpperCell_19_19
  · exact degreeTwelve_modelB_explicitUpperCell_19_20
  · exact degreeTwelve_modelB_explicitUpperCell_19_21
  · exact degreeTwelve_modelB_explicitUpperCell_19_22
  · exact degreeTwelve_modelB_explicitUpperCell_19_23
  · exact degreeTwelve_modelB_explicitUpperCell_19_24
  · exact degreeTwelve_modelB_explicitUpperCell_19_25
  · exact degreeTwelve_modelB_explicitUpperCell_19_26
  · exact degreeTwelve_modelB_explicitUpperCell_19_27
  · exact degreeTwelve_modelB_explicitUpperCell_19_28

end

end Submission.Section7LowIndexSearch
