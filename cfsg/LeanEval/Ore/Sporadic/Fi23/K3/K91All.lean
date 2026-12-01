module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_20
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_21
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_22
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_23
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_24
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_25
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_26
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_27
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_28
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_29
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_30
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_31
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_32
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_33
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_34
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_35
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_36
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_37
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_38
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_39
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_40
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_41
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_42
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_43
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_44
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_45
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_46
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_47
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_48
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_49
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_0_50
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K91_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_91 : ∀ i < 6, Asm.HclsAt Asm.A (91 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (91 : Fin 97) 0 [(0, 490), (490, 378), (868, 753), (1621, 517), (2138, 454), (2592, 571), (3163, 525), (3688, 534), (4222, 431), (4653, 515), (5168, 605), (5773, 522), (6295, 490), (6785, 642), (7427, 703), (8130, 628), (8758, 695), (9453, 668), (10121, 544), (10665, 602), (11267, 812), (12079, 598), (12677, 751), (13428, 663), (14091, 523), (14614, 690), (15304, 476), (15780, 892), (16672, 675), (17347, 541), (17888, 541), (18429, 929), (19358, 750), (20108, 516), (20624, 597), (21221, 749), (21970, 607), (22577, 736), (23313, 815), (24128, 635), (24763, 740), (25503, 612), (26115, 460), (26575, 577), (27152, 691), (27843, 606), (28449, 572), (29021, 810), (29831, 558), (30389, 736), (31125, 546)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k91_0_0
    · exact k91_0_1
    · exact k91_0_2
    · exact k91_0_3
    · exact k91_0_4
    · exact k91_0_5
    · exact k91_0_6
    · exact k91_0_7
    · exact k91_0_8
    · exact k91_0_9
    · exact k91_0_10
    · exact k91_0_11
    · exact k91_0_12
    · exact k91_0_13
    · exact k91_0_14
    · exact k91_0_15
    · exact k91_0_16
    · exact k91_0_17
    · exact k91_0_18
    · exact k91_0_19
    · exact k91_0_20
    · exact k91_0_21
    · exact k91_0_22
    · exact k91_0_23
    · exact k91_0_24
    · exact k91_0_25
    · exact k91_0_26
    · exact k91_0_27
    · exact k91_0_28
    · exact k91_0_29
    · exact k91_0_30
    · exact k91_0_31
    · exact k91_0_32
    · exact k91_0_33
    · exact k91_0_34
    · exact k91_0_35
    · exact k91_0_36
    · exact k91_0_37
    · exact k91_0_38
    · exact k91_0_39
    · exact k91_0_40
    · exact k91_0_41
    · exact k91_0_42
    · exact k91_0_43
    · exact k91_0_44
    · exact k91_0_45
    · exact k91_0_46
    · exact k91_0_47
    · exact k91_0_48
    · exact k91_0_49
    · exact k91_0_50
  · refine Asm.hclsAt_of_cover Asm.A (91 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k91_1_0
  · refine Asm.hclsAt_of_cover Asm.A (91 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k91_2_0
  · refine Asm.hclsAt_of_cover Asm.A (91 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k91_3_0
  · refine Asm.hclsAt_of_cover Asm.A (91 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k91_4_0
  · refine Asm.hclsAt_of_cover Asm.A (91 : Fin 97) 5 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k91_5_0

end CFSG.LeanEval.Ore.Fi23S
