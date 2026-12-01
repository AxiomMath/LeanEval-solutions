module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_20
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_21
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_22
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_23
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_24
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_25
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_26
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_27
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_28
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_29
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_30
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_31
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_32
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_33
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_34
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_35
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_36
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_37
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_38
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_39
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_40
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_41
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_42
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_43
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_44
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_45
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_46
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_47
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_48
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_49
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_50
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_51
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_52
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_53
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_0_54
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_4_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_4_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_4_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_4_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_4_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_4_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K72_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_72 : ∀ i < 6, Asm.HclsAt Asm.A (72 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (72 : Fin 97) 0 [(0, 578), (578, 578), (1156, 578), (1734, 578), (2312, 578), (2890, 578), (3468, 578), (4046, 578), (4624, 578), (5202, 578), (5780, 578), (6358, 578), (6936, 578), (7514, 578), (8092, 578), (8670, 578), (9248, 578), (9826, 578), (10404, 578), (10982, 578), (11560, 578), (12138, 578), (12716, 578), (13294, 578), (13872, 578), (14450, 578), (15028, 578), (15606, 578), (16184, 578), (16762, 578), (17340, 578), (17918, 578), (18496, 578), (19074, 578), (19652, 578), (20230, 578), (20808, 578), (21386, 578), (21964, 578), (22542, 578), (23120, 578), (23698, 578), (24276, 578), (24854, 578), (25432, 578), (26010, 578), (26588, 578), (27166, 578), (27744, 578), (28322, 578), (28900, 578), (29478, 578), (30056, 578), (30634, 578), (31212, 459)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k72_0_0
    · exact k72_0_1
    · exact k72_0_2
    · exact k72_0_3
    · exact k72_0_4
    · exact k72_0_5
    · exact k72_0_6
    · exact k72_0_7
    · exact k72_0_8
    · exact k72_0_9
    · exact k72_0_10
    · exact k72_0_11
    · exact k72_0_12
    · exact k72_0_13
    · exact k72_0_14
    · exact k72_0_15
    · exact k72_0_16
    · exact k72_0_17
    · exact k72_0_18
    · exact k72_0_19
    · exact k72_0_20
    · exact k72_0_21
    · exact k72_0_22
    · exact k72_0_23
    · exact k72_0_24
    · exact k72_0_25
    · exact k72_0_26
    · exact k72_0_27
    · exact k72_0_28
    · exact k72_0_29
    · exact k72_0_30
    · exact k72_0_31
    · exact k72_0_32
    · exact k72_0_33
    · exact k72_0_34
    · exact k72_0_35
    · exact k72_0_36
    · exact k72_0_37
    · exact k72_0_38
    · exact k72_0_39
    · exact k72_0_40
    · exact k72_0_41
    · exact k72_0_42
    · exact k72_0_43
    · exact k72_0_44
    · exact k72_0_45
    · exact k72_0_46
    · exact k72_0_47
    · exact k72_0_48
    · exact k72_0_49
    · exact k72_0_50
    · exact k72_0_51
    · exact k72_0_52
    · exact k72_0_53
    · exact k72_0_54
  · refine Asm.hclsAt_of_cover Asm.A (72 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k72_1_0
  · refine Asm.hclsAt_of_cover Asm.A (72 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k72_2_0
  · refine Asm.hclsAt_of_cover Asm.A (72 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k72_3_0
  · refine Asm.hclsAt_of_cover Asm.A (72 : Fin 97) 4 [(0, 172), (172, 203), (375, 178), (553, 195), (748, 144), (892, 200), (1092, 168)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k72_4_0
    · exact k72_4_1
    · exact k72_4_2
    · exact k72_4_3
    · exact k72_4_4
    · exact k72_4_5
    · exact k72_4_6
  · refine Asm.hclsAt_of_cover Asm.A (72 : Fin 97) 5 [(0, 4)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k72_5_0

end CFSG.LeanEval.Ore.Fi23S
