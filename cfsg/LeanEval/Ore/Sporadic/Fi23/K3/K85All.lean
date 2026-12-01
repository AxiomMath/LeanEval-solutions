module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_20
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_21
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_22
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_23
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_24
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_25
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_26
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_27
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_28
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_29
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_30
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_31
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_32
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_33
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_34
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_35
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_36
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_37
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_38
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_39
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_40
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_41
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_42
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_43
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_44
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_45
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_46
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_47
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_48
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_49
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_50
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_51
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_52
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_53
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_54
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_55
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_56
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_57
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_58
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_59
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_60
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_0_61
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_4_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_4_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K85_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_85 : ∀ i < 6, Asm.HclsAt Asm.A (85 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (85 : Fin 97) 0 [(0, 514), (514, 514), (1028, 514), (1542, 514), (2056, 514), (2570, 514), (3084, 514), (3598, 514), (4112, 514), (4626, 514), (5140, 514), (5654, 514), (6168, 514), (6682, 514), (7196, 514), (7710, 514), (8224, 514), (8738, 514), (9252, 514), (9766, 514), (10280, 514), (10794, 514), (11308, 514), (11822, 514), (12336, 514), (12850, 514), (13364, 514), (13878, 514), (14392, 514), (14906, 514), (15420, 514), (15934, 514), (16448, 514), (16962, 514), (17476, 514), (17990, 514), (18504, 514), (19018, 514), (19532, 514), (20046, 514), (20560, 514), (21074, 514), (21588, 514), (22102, 514), (22616, 514), (23130, 514), (23644, 514), (24158, 514), (24672, 514), (25186, 514), (25700, 514), (26214, 514), (26728, 514), (27242, 514), (27756, 514), (28270, 514), (28784, 514), (29298, 514), (29812, 514), (30326, 514), (30840, 514), (31354, 317)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k85_0_0
    · exact k85_0_1
    · exact k85_0_2
    · exact k85_0_3
    · exact k85_0_4
    · exact k85_0_5
    · exact k85_0_6
    · exact k85_0_7
    · exact k85_0_8
    · exact k85_0_9
    · exact k85_0_10
    · exact k85_0_11
    · exact k85_0_12
    · exact k85_0_13
    · exact k85_0_14
    · exact k85_0_15
    · exact k85_0_16
    · exact k85_0_17
    · exact k85_0_18
    · exact k85_0_19
    · exact k85_0_20
    · exact k85_0_21
    · exact k85_0_22
    · exact k85_0_23
    · exact k85_0_24
    · exact k85_0_25
    · exact k85_0_26
    · exact k85_0_27
    · exact k85_0_28
    · exact k85_0_29
    · exact k85_0_30
    · exact k85_0_31
    · exact k85_0_32
    · exact k85_0_33
    · exact k85_0_34
    · exact k85_0_35
    · exact k85_0_36
    · exact k85_0_37
    · exact k85_0_38
    · exact k85_0_39
    · exact k85_0_40
    · exact k85_0_41
    · exact k85_0_42
    · exact k85_0_43
    · exact k85_0_44
    · exact k85_0_45
    · exact k85_0_46
    · exact k85_0_47
    · exact k85_0_48
    · exact k85_0_49
    · exact k85_0_50
    · exact k85_0_51
    · exact k85_0_52
    · exact k85_0_53
    · exact k85_0_54
    · exact k85_0_55
    · exact k85_0_56
    · exact k85_0_57
    · exact k85_0_58
    · exact k85_0_59
    · exact k85_0_60
    · exact k85_0_61
  · refine Asm.hclsAt_of_cover Asm.A (85 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k85_1_0
  · refine Asm.hclsAt_of_cover Asm.A (85 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k85_2_0
  · refine Asm.hclsAt_of_cover Asm.A (85 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k85_3_0
  · refine Asm.hclsAt_of_cover Asm.A (85 : Fin 97) 4 [(0, 494), (494, 438), (932, 328)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact k85_4_0
    · exact k85_4_1
    · exact k85_4_2
  · refine Asm.hclsAt_of_cover Asm.A (85 : Fin 97) 5 [(0, 4)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k85_5_0

end CFSG.LeanEval.Ore.Fi23S
