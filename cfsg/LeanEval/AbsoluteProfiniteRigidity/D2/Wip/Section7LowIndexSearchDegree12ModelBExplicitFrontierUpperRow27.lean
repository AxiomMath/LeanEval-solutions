module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.APRH.HintCore
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBFlatFrontierData

@[expose] public section

/-! Size-16 upper-grid cells for model B, row 27. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

private theorem degreeTwelve_modelB_explicitUpperCell_27_27_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[2004, 4137, 6081, 4245], [6087, 2010, 4143, 1], [4140, 6084, 2007, 1], [6207, 1, 1, 2022]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_27_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 6189, 1], [4251, 1, 1, 6195], [1, 4248, 1, 1], [4155, 6099, 4263, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_27_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [6192, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_27_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_27_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 6213, 1, 6105], [1, 1, 6210, 4158], [4254, 1, 1, 6198], [1, 4260, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_27_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[2028, 4161, 1, 4269], [6102, 2025, 1, 1], [1, 1, 2013, 4146], [6204, 1, 6096, 2019]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_27_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [4266, 1, 1, 1], [6090, 1, 1, 1], [4152, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_27_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_27_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 4257, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_27_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 6201, 4149, 6093], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_27_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[2016, 1, 1, 1], [1, 2058, 4299, 6243], [1, 6261, 2076, 4317], [1, 4308, 6252, 2067]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_27_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [4002, 1, 1, 5946], [1, 4020, 1, 1], [1, 1, 4011, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_27_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_27_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_27_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 5952, 1, 1], [1, 1, 5970, 1], [1, 1, 1, 5961], [1, 4005, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_27_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[2064, 4305, 6249, 4008], [6267, 2082, 4323, 1], [4314, 6258, 2073, 1], [5949, 1, 1, 2061]]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_27_27 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock27
      degreeTwelveModelBFrontierBlock27 = true := by
  rw [degreeTwelve_modelB_frontierBlock27_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_27_27_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_27_27_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_27_27_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_27_27_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_27_27_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_27_27_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_27_27_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_27_27_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_27_27_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_27_27_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_27_27_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_27_27_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_27_27_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_27_27_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_27_27_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_27_27_shard_3_3

private theorem degreeTwelve_modelB_explicitUpperCell_27_28_shard_0_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_28_shard_0_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_28_shard_0_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_28_shard_0_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[], [], [], []]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_28_shard_1_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_28_shard_1_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_28_shard_1_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_28_shard_1_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.take 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[], [], [], []]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_28_shard_2_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [5964, 1, 1, 1], [1, 5955, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_28_shard_2_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_28_shard_2_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_28_shard_2_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).take 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[], [], [], []]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_28_shard_3_0 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [4026, 1, 1, 1], [1, 4017, 1, 1], [4302, 6246, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_28_shard_3_1 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.take 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_28_shard_3_2 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).take 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
    (by decide +kernel)

private theorem degreeTwelve_modelB_explicitUpperCell_27_28_shard_3_3 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0)
      ((degreeTwelveModelBFlatFrontierBlock27.drop 8).drop 4)
      ((degreeTwelveModelBFlatFrontierBlock28.drop 8).drop 4) = true :=
  explicitOutcomeB_of_hints _ _ _
    [[], [], [], []]
    (by decide +kernel)

theorem degreeTwelve_modelB_explicitUpperCell_27_28 :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) degreeTwelveModelBFrontierBlock27
      degreeTwelveModelBFrontierBlock28 = true := by
  rw [degreeTwelve_modelB_frontierBlock27_eq_flat, degreeTwelve_modelB_frontierBlock28_eq_flat]
  apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (rowSplit := 8) (candidateSplit := 8)
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_27_28_shard_0_0
    · exact degreeTwelve_modelB_explicitUpperCell_27_28_shard_0_1
    · exact degreeTwelve_modelB_explicitUpperCell_27_28_shard_1_0
    · exact degreeTwelve_modelB_explicitUpperCell_27_28_shard_1_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_27_28_shard_0_2
    · exact degreeTwelve_modelB_explicitUpperCell_27_28_shard_0_3
    · exact degreeTwelve_modelB_explicitUpperCell_27_28_shard_1_2
    · exact degreeTwelve_modelB_explicitUpperCell_27_28_shard_1_3
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_27_28_shard_2_0
    · exact degreeTwelve_modelB_explicitUpperCell_27_28_shard_2_1
    · exact degreeTwelve_modelB_explicitUpperCell_27_28_shard_3_0
    · exact degreeTwelve_modelB_explicitUpperCell_27_28_shard_3_1
  · apply checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
      (rowSplit := 4) (candidateSplit := 4)
    · exact degreeTwelve_modelB_explicitUpperCell_27_28_shard_2_2
    · exact degreeTwelve_modelB_explicitUpperCell_27_28_shard_2_3
    · exact degreeTwelve_modelB_explicitUpperCell_27_28_shard_3_2
    · exact degreeTwelve_modelB_explicitUpperCell_27_28_shard_3_3

theorem degreeTwelve_modelB_explicitUpperRow_27
    (j : Fin 29) (h : 27 ≤ j.val) :
    checkNormalFormTerminalStatesExplicitOutcome model12B.x
      (checkedOutcomeDegreeTwelveB 0) (degreeTwelveModelBFrontierBlocks ⟨27, by omega⟩)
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
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · exact degreeTwelve_modelB_explicitUpperCell_27_27
  · exact degreeTwelve_modelB_explicitUpperCell_27_28

end

end Submission.Section7LowIndexSearch
