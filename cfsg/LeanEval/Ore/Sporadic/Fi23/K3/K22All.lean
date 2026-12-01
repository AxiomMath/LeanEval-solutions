module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_20
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_21
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_22
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_23
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_24
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_25
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_26
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_27
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_28
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_29
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_30
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_31
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_32
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_33
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_34
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_35
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_36
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_37
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_38
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_39
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_40
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_41
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_42
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_43
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_44
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_45
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_46
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_47
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_48
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_49
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_50
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_51
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_52
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_53
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_54
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_0_55
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K22_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_22 : ∀ i < 6, Asm.HclsAt Asm.A (22 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (22 : Fin 97) 0 [(0, 460), (460, 368), (828, 612), (1440, 601), (2041, 449), (2490, 554), (3044, 494), (3538, 534), (4072, 574), (4646, 545), (5191, 617), (5808, 605), (6413, 510), (6923, 541), (7464, 449), (7913, 490), (8403, 542), (8945, 581), (9526, 561), (10087, 456), (10543, 499), (11042, 678), (11720, 542), (12262, 738), (13000, 665), (13665, 499), (14164, 579), (14743, 541), (15284, 505), (15789, 655), (16444, 535), (16979, 574), (17553, 609), (18162, 549), (18711, 643), (19354, 658), (20012, 502), (20514, 499), (21013, 600), (21613, 749), (22362, 526), (22888, 596), (23484, 716), (24200, 623), (24823, 532), (25355, 543), (25898, 613), (26511, 630), (27141, 570), (27711, 491), (28202, 571), (28773, 559), (29332, 682), (30014, 704), (30718, 805), (31523, 148)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k22_0_0
    · exact k22_0_1
    · exact k22_0_2
    · exact k22_0_3
    · exact k22_0_4
    · exact k22_0_5
    · exact k22_0_6
    · exact k22_0_7
    · exact k22_0_8
    · exact k22_0_9
    · exact k22_0_10
    · exact k22_0_11
    · exact k22_0_12
    · exact k22_0_13
    · exact k22_0_14
    · exact k22_0_15
    · exact k22_0_16
    · exact k22_0_17
    · exact k22_0_18
    · exact k22_0_19
    · exact k22_0_20
    · exact k22_0_21
    · exact k22_0_22
    · exact k22_0_23
    · exact k22_0_24
    · exact k22_0_25
    · exact k22_0_26
    · exact k22_0_27
    · exact k22_0_28
    · exact k22_0_29
    · exact k22_0_30
    · exact k22_0_31
    · exact k22_0_32
    · exact k22_0_33
    · exact k22_0_34
    · exact k22_0_35
    · exact k22_0_36
    · exact k22_0_37
    · exact k22_0_38
    · exact k22_0_39
    · exact k22_0_40
    · exact k22_0_41
    · exact k22_0_42
    · exact k22_0_43
    · exact k22_0_44
    · exact k22_0_45
    · exact k22_0_46
    · exact k22_0_47
    · exact k22_0_48
    · exact k22_0_49
    · exact k22_0_50
    · exact k22_0_51
    · exact k22_0_52
    · exact k22_0_53
    · exact k22_0_54
    · exact k22_0_55
  · refine Asm.hclsAt_of_cover Asm.A (22 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k22_1_0
  · refine Asm.hclsAt_of_cover Asm.A (22 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k22_2_0
  · refine Asm.hclsAt_of_cover Asm.A (22 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k22_3_0
  · refine Asm.hclsAt_of_cover Asm.A (22 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k22_4_0
  · refine Asm.hclsAt_of_cover Asm.A (22 : Fin 97) 5 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k22_5_0

end CFSG.LeanEval.Ore.Fi23S
