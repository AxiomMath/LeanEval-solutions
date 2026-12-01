module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_20
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_21
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_22
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_23
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_24
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_25
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_26
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_27
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_28
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_29
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_30
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_31
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_32
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_33
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_34
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_35
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_0_36
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K81_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_81 : ∀ i < 6, Asm.HclsAt Asm.A (81 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (81 : Fin 97) 0 [(0, 839), (839, 1018), (1857, 890), (2747, 586), (3333, 434), (3767, 377), (4144, 753), (4897, 490), (5387, 1079), (6466, 825), (7291, 1311), (8602, 652), (9254, 999), (10253, 1026), (11279, 807), (12086, 1387), (13473, 522), (13995, 1683), (15678, 916), (16594, 814), (17408, 757), (18165, 1001), (19166, 862), (20028, 659), (20687, 909), (21596, 493), (22089, 951), (23040, 1018), (24058, 1002), (25060, 1234), (26294, 662), (26956, 681), (27637, 510), (28147, 1036), (29183, 808), (29991, 1314), (31305, 366)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k81_0_0
    · exact k81_0_1
    · exact k81_0_2
    · exact k81_0_3
    · exact k81_0_4
    · exact k81_0_5
    · exact k81_0_6
    · exact k81_0_7
    · exact k81_0_8
    · exact k81_0_9
    · exact k81_0_10
    · exact k81_0_11
    · exact k81_0_12
    · exact k81_0_13
    · exact k81_0_14
    · exact k81_0_15
    · exact k81_0_16
    · exact k81_0_17
    · exact k81_0_18
    · exact k81_0_19
    · exact k81_0_20
    · exact k81_0_21
    · exact k81_0_22
    · exact k81_0_23
    · exact k81_0_24
    · exact k81_0_25
    · exact k81_0_26
    · exact k81_0_27
    · exact k81_0_28
    · exact k81_0_29
    · exact k81_0_30
    · exact k81_0_31
    · exact k81_0_32
    · exact k81_0_33
    · exact k81_0_34
    · exact k81_0_35
    · exact k81_0_36
  · refine Asm.hclsAt_of_cover Asm.A (81 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k81_1_0
  · refine Asm.hclsAt_of_cover Asm.A (81 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k81_2_0
  · refine Asm.hclsAt_of_cover Asm.A (81 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k81_3_0
  · refine Asm.hclsAt_of_cover Asm.A (81 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k81_4_0
  · refine Asm.hclsAt_of_cover Asm.A (81 : Fin 97) 5 [(0, 4)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k81_5_0

end CFSG.LeanEval.Ore.Fi23S
