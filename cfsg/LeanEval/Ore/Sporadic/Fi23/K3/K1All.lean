module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K1_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K1_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K1_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K1_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K1_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K1_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K1_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K1_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K1_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K1_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K1_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K1_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K1_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K1_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K1_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K1_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K1_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K1_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K1_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K1_0_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K1_0_20
public import LeanEval.Ore.Sporadic.Fi23.K3.K1_0_21
public import LeanEval.Ore.Sporadic.Fi23.K3.K1_0_22
public import LeanEval.Ore.Sporadic.Fi23.K3.K1_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K1_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K1_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K1_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K1_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_1 : ∀ i < 6, Asm.HclsAt Asm.A (1 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (1 : Fin 97) 0 [(0, 1552), (1552, 1409), (2961, 1000), (3961, 1377), (5338, 1513), (6851, 779), (7630, 1249), (8879, 1319), (10198, 1454), (11652, 1289), (12941, 1188), (14129, 1182), (15311, 1374), (16685, 1749), (18434, 1375), (19809, 1499), (21308, 2106), (23414, 1249), (24663, 1710), (26373, 1523), (27896, 1418), (29314, 1387), (30701, 970)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k1_0_0
    · exact k1_0_1
    · exact k1_0_2
    · exact k1_0_3
    · exact k1_0_4
    · exact k1_0_5
    · exact k1_0_6
    · exact k1_0_7
    · exact k1_0_8
    · exact k1_0_9
    · exact k1_0_10
    · exact k1_0_11
    · exact k1_0_12
    · exact k1_0_13
    · exact k1_0_14
    · exact k1_0_15
    · exact k1_0_16
    · exact k1_0_17
    · exact k1_0_18
    · exact k1_0_19
    · exact k1_0_20
    · exact k1_0_21
    · exact k1_0_22
  · refine Asm.hclsAt_of_cover Asm.A (1 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k1_1_0
  · refine Asm.hclsAt_of_cover Asm.A (1 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k1_2_0
  · refine Asm.hclsAt_of_cover Asm.A (1 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k1_3_0
  · refine Asm.hclsAt_of_cover Asm.A (1 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k1_4_0
  · refine Asm.hclsAt_of_cover Asm.A (1 : Fin 97) 5 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k1_5_0

end CFSG.LeanEval.Ore.Fi23S
