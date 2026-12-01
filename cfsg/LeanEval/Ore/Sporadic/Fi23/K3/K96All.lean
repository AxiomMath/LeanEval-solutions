module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_20
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_21
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_22
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_23
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_24
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_25
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_26
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_27
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_28
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_29
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_30
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_31
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_32
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_33
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_34
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_35
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_36
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_37
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_38
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_39
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_40
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_41
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_42
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_43
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_44
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_45
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_46
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_47
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_48
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_49
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_50
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_51
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_52
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_53
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_54
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_55
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_56
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_57
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_0_58
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K96_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_96 : ∀ i < 6, Asm.HclsAt Asm.A (96 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (96 : Fin 97) 0 [(0, 391), (391, 436), (827, 499), (1326, 445), (1771, 479), (2250, 422), (2672, 683), (3355, 701), (4056, 441), (4497, 269), (4766, 499), (5265, 609), (5874, 459), (6333, 636), (6969, 499), (7468, 694), (8162, 499), (8661, 478), (9139, 702), (9841, 428), (10269, 499), (10768, 499), (11267, 1147), (12414, 760), (13174, 394), (13568, 457), (14025, 580), (14605, 604), (15209, 938), (16147, 394), (16541, 501), (17042, 537), (17579, 473), (18052, 409), (18461, 593), (19054, 415), (19469, 456), (19925, 360), (20285, 404), (20689, 549), (21238, 454), (21692, 507), (22199, 544), (22743, 499), (23242, 686), (23928, 562), (24490, 430), (24920, 665), (25585, 517), (26102, 658), (26760, 595), (27355, 347), (27702, 503), (28205, 887), (29092, 703), (29795, 702), (30497, 436), (30933, 562), (31495, 176)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k96_0_0
    · exact k96_0_1
    · exact k96_0_2
    · exact k96_0_3
    · exact k96_0_4
    · exact k96_0_5
    · exact k96_0_6
    · exact k96_0_7
    · exact k96_0_8
    · exact k96_0_9
    · exact k96_0_10
    · exact k96_0_11
    · exact k96_0_12
    · exact k96_0_13
    · exact k96_0_14
    · exact k96_0_15
    · exact k96_0_16
    · exact k96_0_17
    · exact k96_0_18
    · exact k96_0_19
    · exact k96_0_20
    · exact k96_0_21
    · exact k96_0_22
    · exact k96_0_23
    · exact k96_0_24
    · exact k96_0_25
    · exact k96_0_26
    · exact k96_0_27
    · exact k96_0_28
    · exact k96_0_29
    · exact k96_0_30
    · exact k96_0_31
    · exact k96_0_32
    · exact k96_0_33
    · exact k96_0_34
    · exact k96_0_35
    · exact k96_0_36
    · exact k96_0_37
    · exact k96_0_38
    · exact k96_0_39
    · exact k96_0_40
    · exact k96_0_41
    · exact k96_0_42
    · exact k96_0_43
    · exact k96_0_44
    · exact k96_0_45
    · exact k96_0_46
    · exact k96_0_47
    · exact k96_0_48
    · exact k96_0_49
    · exact k96_0_50
    · exact k96_0_51
    · exact k96_0_52
    · exact k96_0_53
    · exact k96_0_54
    · exact k96_0_55
    · exact k96_0_56
    · exact k96_0_57
    · exact k96_0_58
  · refine Asm.hclsAt_of_cover Asm.A (96 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k96_1_0
  · refine Asm.hclsAt_of_cover Asm.A (96 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k96_2_0
  · refine Asm.hclsAt_of_cover Asm.A (96 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k96_3_0
  · refine Asm.hclsAt_of_cover Asm.A (96 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k96_4_0
  · refine Asm.hclsAt_of_cover Asm.A (96 : Fin 97) 5 [(0, 4)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k96_5_0

end CFSG.LeanEval.Ore.Fi23S
