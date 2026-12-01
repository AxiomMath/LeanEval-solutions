module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_20
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_21
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_22
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_23
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_24
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_25
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_26
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_27
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_28
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_29
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_30
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_31
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_32
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_33
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_34
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_35
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_36
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_37
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_38
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_39
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_40
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_41
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_42
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_43
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_44
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_45
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_46
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_47
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_48
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_49
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_50
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_51
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_52
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_53
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_54
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_55
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_56
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_57
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_58
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_0_59
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K44_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_44 : ∀ i < 6, Asm.HclsAt Asm.A (44 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (44 : Fin 97) 0 [(0, 511), (511, 662), (1173, 410), (1583, 347), (1930, 358), (2288, 429), (2717, 584), (3301, 452), (3753, 499), (4252, 458), (4710, 424), (5134, 587), (5721, 591), (6312, 474), (6786, 415), (7201, 440), (7641, 619), (8260, 409), (8669, 551), (9220, 577), (9797, 414), (10211, 603), (10814, 548), (11362, 622), (11984, 499), (12483, 785), (13268, 505), (13773, 327), (14100, 471), (14571, 455), (15026, 564), (15590, 557), (16147, 447), (16594, 505), (17099, 554), (17653, 661), (18314, 627), (18941, 619), (19560, 420), (19980, 532), (20512, 491), (21003, 633), (21636, 664), (22300, 487), (22787, 749), (23536, 638), (24174, 535), (24709, 611), (25320, 558), (25878, 677), (26555, 514), (27069, 639), (27708, 470), (28178, 510), (28688, 371), (29059, 425), (29484, 514), (29998, 631), (30629, 511), (31140, 531)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k44_0_0
    · exact k44_0_1
    · exact k44_0_2
    · exact k44_0_3
    · exact k44_0_4
    · exact k44_0_5
    · exact k44_0_6
    · exact k44_0_7
    · exact k44_0_8
    · exact k44_0_9
    · exact k44_0_10
    · exact k44_0_11
    · exact k44_0_12
    · exact k44_0_13
    · exact k44_0_14
    · exact k44_0_15
    · exact k44_0_16
    · exact k44_0_17
    · exact k44_0_18
    · exact k44_0_19
    · exact k44_0_20
    · exact k44_0_21
    · exact k44_0_22
    · exact k44_0_23
    · exact k44_0_24
    · exact k44_0_25
    · exact k44_0_26
    · exact k44_0_27
    · exact k44_0_28
    · exact k44_0_29
    · exact k44_0_30
    · exact k44_0_31
    · exact k44_0_32
    · exact k44_0_33
    · exact k44_0_34
    · exact k44_0_35
    · exact k44_0_36
    · exact k44_0_37
    · exact k44_0_38
    · exact k44_0_39
    · exact k44_0_40
    · exact k44_0_41
    · exact k44_0_42
    · exact k44_0_43
    · exact k44_0_44
    · exact k44_0_45
    · exact k44_0_46
    · exact k44_0_47
    · exact k44_0_48
    · exact k44_0_49
    · exact k44_0_50
    · exact k44_0_51
    · exact k44_0_52
    · exact k44_0_53
    · exact k44_0_54
    · exact k44_0_55
    · exact k44_0_56
    · exact k44_0_57
    · exact k44_0_58
    · exact k44_0_59
  · refine Asm.hclsAt_of_cover Asm.A (44 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k44_1_0
  · refine Asm.hclsAt_of_cover Asm.A (44 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k44_2_0
  · refine Asm.hclsAt_of_cover Asm.A (44 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k44_3_0
  · refine Asm.hclsAt_of_cover Asm.A (44 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k44_4_0
  · refine Asm.hclsAt_of_cover Asm.A (44 : Fin 97) 5 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k44_5_0

end CFSG.LeanEval.Ore.Fi23S
