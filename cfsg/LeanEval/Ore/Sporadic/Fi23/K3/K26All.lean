module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_20
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_21
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_22
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_23
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_24
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_25
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_26
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_27
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_28
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_29
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_30
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_31
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_32
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_33
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_0_34
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K26_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_26 : ∀ i < 6, Asm.HclsAt Asm.A (26 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (26 : Fin 97) 0 [(0, 925), (925, 925), (1850, 925), (2775, 925), (3700, 925), (4625, 925), (5550, 925), (6475, 925), (7400, 925), (8325, 925), (9250, 925), (10175, 925), (11100, 925), (12025, 925), (12950, 925), (13875, 925), (14800, 925), (15725, 925), (16650, 925), (17575, 925), (18500, 925), (19425, 925), (20350, 925), (21275, 925), (22200, 925), (23125, 925), (24050, 925), (24975, 925), (25900, 925), (26825, 925), (27750, 925), (28675, 925), (29600, 925), (30525, 925), (31450, 221)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k26_0_0
    · exact k26_0_1
    · exact k26_0_2
    · exact k26_0_3
    · exact k26_0_4
    · exact k26_0_5
    · exact k26_0_6
    · exact k26_0_7
    · exact k26_0_8
    · exact k26_0_9
    · exact k26_0_10
    · exact k26_0_11
    · exact k26_0_12
    · exact k26_0_13
    · exact k26_0_14
    · exact k26_0_15
    · exact k26_0_16
    · exact k26_0_17
    · exact k26_0_18
    · exact k26_0_19
    · exact k26_0_20
    · exact k26_0_21
    · exact k26_0_22
    · exact k26_0_23
    · exact k26_0_24
    · exact k26_0_25
    · exact k26_0_26
    · exact k26_0_27
    · exact k26_0_28
    · exact k26_0_29
    · exact k26_0_30
    · exact k26_0_31
    · exact k26_0_32
    · exact k26_0_33
    · exact k26_0_34
  · refine Asm.hclsAt_of_cover Asm.A (26 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k26_1_0
  · refine Asm.hclsAt_of_cover Asm.A (26 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k26_2_0
  · refine Asm.hclsAt_of_cover Asm.A (26 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k26_3_0
  · refine Asm.hclsAt_of_cover Asm.A (26 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k26_4_0
  · refine Asm.hclsAt_of_cover Asm.A (26 : Fin 97) 5 [(0, 4)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k26_5_0

end CFSG.LeanEval.Ore.Fi23S
