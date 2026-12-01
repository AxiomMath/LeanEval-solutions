module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_20
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_21
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_22
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_23
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_24
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_25
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_26
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_27
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_28
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_29
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_30
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_31
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_32
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_33
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_34
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_35
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_36
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_0_37
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K67_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_67 : ∀ i < 6, Asm.HclsAt Asm.A (67 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (67 : Fin 97) 0 [(0, 441), (441, 658), (1099, 1146), (2245, 611), (2856, 849), (3705, 940), (4645, 779), (5424, 978), (6402, 749), (7151, 746), (7897, 1364), (9261, 1067), (10328, 633), (10961, 959), (11920, 565), (12485, 851), (13336, 1202), (14538, 1172), (15710, 663), (16373, 916), (17289, 1111), (18400, 602), (19002, 839), (19841, 972), (20813, 1249), (22062, 905), (22967, 902), (23869, 763), (24632, 850), (25482, 707), (26189, 565), (26754, 575), (27329, 890), (28219, 499), (28718, 795), (29513, 677), (30190, 829), (31019, 652)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k67_0_0
    · exact k67_0_1
    · exact k67_0_2
    · exact k67_0_3
    · exact k67_0_4
    · exact k67_0_5
    · exact k67_0_6
    · exact k67_0_7
    · exact k67_0_8
    · exact k67_0_9
    · exact k67_0_10
    · exact k67_0_11
    · exact k67_0_12
    · exact k67_0_13
    · exact k67_0_14
    · exact k67_0_15
    · exact k67_0_16
    · exact k67_0_17
    · exact k67_0_18
    · exact k67_0_19
    · exact k67_0_20
    · exact k67_0_21
    · exact k67_0_22
    · exact k67_0_23
    · exact k67_0_24
    · exact k67_0_25
    · exact k67_0_26
    · exact k67_0_27
    · exact k67_0_28
    · exact k67_0_29
    · exact k67_0_30
    · exact k67_0_31
    · exact k67_0_32
    · exact k67_0_33
    · exact k67_0_34
    · exact k67_0_35
    · exact k67_0_36
    · exact k67_0_37
  · refine Asm.hclsAt_of_cover Asm.A (67 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k67_1_0
  · refine Asm.hclsAt_of_cover Asm.A (67 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k67_2_0
  · refine Asm.hclsAt_of_cover Asm.A (67 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k67_3_0
  · refine Asm.hclsAt_of_cover Asm.A (67 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k67_4_0
  · refine Asm.hclsAt_of_cover Asm.A (67 : Fin 97) 5 [(0, 4)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k67_5_0

end CFSG.LeanEval.Ore.Fi23S
