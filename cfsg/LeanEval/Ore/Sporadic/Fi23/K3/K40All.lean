module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_20
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_21
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_22
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_23
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_24
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_25
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_26
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_27
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_28
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_29
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_0_30
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K40_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_40 : ∀ i < 6, Asm.HclsAt Asm.A (40 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (40 : Fin 97) 0 [(0, 1237), (1237, 1027), (2264, 999), (3263, 1264), (4527, 877), (5404, 850), (6254, 1041), (7295, 999), (8294, 1016), (9310, 950), (10260, 1186), (11446, 764), (12210, 999), (13209, 903), (14112, 981), (15093, 1028), (16121, 999), (17120, 1096), (18216, 999), (19215, 1019), (20234, 1110), (21344, 975), (22319, 940), (23259, 999), (24258, 1277), (25535, 1059), (26594, 1216), (27810, 1003), (28813, 1007), (29820, 999), (30819, 852)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k40_0_0
    · exact k40_0_1
    · exact k40_0_2
    · exact k40_0_3
    · exact k40_0_4
    · exact k40_0_5
    · exact k40_0_6
    · exact k40_0_7
    · exact k40_0_8
    · exact k40_0_9
    · exact k40_0_10
    · exact k40_0_11
    · exact k40_0_12
    · exact k40_0_13
    · exact k40_0_14
    · exact k40_0_15
    · exact k40_0_16
    · exact k40_0_17
    · exact k40_0_18
    · exact k40_0_19
    · exact k40_0_20
    · exact k40_0_21
    · exact k40_0_22
    · exact k40_0_23
    · exact k40_0_24
    · exact k40_0_25
    · exact k40_0_26
    · exact k40_0_27
    · exact k40_0_28
    · exact k40_0_29
    · exact k40_0_30
  · refine Asm.hclsAt_of_cover Asm.A (40 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k40_1_0
  · refine Asm.hclsAt_of_cover Asm.A (40 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k40_2_0
  · refine Asm.hclsAt_of_cover Asm.A (40 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k40_3_0
  · refine Asm.hclsAt_of_cover Asm.A (40 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k40_4_0
  · refine Asm.hclsAt_of_cover Asm.A (40 : Fin 97) 5 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k40_5_0

end CFSG.LeanEval.Ore.Fi23S
