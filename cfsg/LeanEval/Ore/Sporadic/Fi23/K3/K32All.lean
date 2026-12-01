module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_20
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_21
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_22
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_23
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_24
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_25
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_26
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_27
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_28
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_29
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_30
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_31
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_32
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_0_33
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K32_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_32 : ∀ i < 6, Asm.HclsAt Asm.A (32 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (32 : Fin 97) 0 [(0, 1062), (1062, 917), (1979, 784), (2763, 1015), (3778, 936), (4714, 781), (5495, 851), (6346, 814), (7160, 960), (8120, 1111), (9231, 979), (10210, 1058), (11268, 843), (12111, 959), (13070, 832), (13902, 1021), (14923, 937), (15860, 1228), (17088, 938), (18026, 925), (18951, 909), (19860, 1067), (20927, 1032), (21959, 795), (22754, 887), (23641, 953), (24594, 735), (25329, 930), (26259, 1067), (27326, 717), (28043, 926), (28969, 856), (29825, 912), (30737, 934)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k32_0_0
    · exact k32_0_1
    · exact k32_0_2
    · exact k32_0_3
    · exact k32_0_4
    · exact k32_0_5
    · exact k32_0_6
    · exact k32_0_7
    · exact k32_0_8
    · exact k32_0_9
    · exact k32_0_10
    · exact k32_0_11
    · exact k32_0_12
    · exact k32_0_13
    · exact k32_0_14
    · exact k32_0_15
    · exact k32_0_16
    · exact k32_0_17
    · exact k32_0_18
    · exact k32_0_19
    · exact k32_0_20
    · exact k32_0_21
    · exact k32_0_22
    · exact k32_0_23
    · exact k32_0_24
    · exact k32_0_25
    · exact k32_0_26
    · exact k32_0_27
    · exact k32_0_28
    · exact k32_0_29
    · exact k32_0_30
    · exact k32_0_31
    · exact k32_0_32
    · exact k32_0_33
  · refine Asm.hclsAt_of_cover Asm.A (32 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k32_1_0
  · refine Asm.hclsAt_of_cover Asm.A (32 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k32_2_0
  · refine Asm.hclsAt_of_cover Asm.A (32 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k32_3_0
  · refine Asm.hclsAt_of_cover Asm.A (32 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k32_4_0
  · refine Asm.hclsAt_of_cover Asm.A (32 : Fin 97) 5 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k32_5_0

end CFSG.LeanEval.Ore.Fi23S
