module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_20
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_21
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_22
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_23
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_24
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_25
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_26
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_27
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_28
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_29
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_30
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_31
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_32
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_33
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_34
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_35
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_36
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_37
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_38
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_39
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_40
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_41
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_42
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_43
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_44
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_45
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_46
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_47
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_48
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_49
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_50
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_51
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_52
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_53
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_54
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_55
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_0_56
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K17_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_17 : ∀ i < 6, Asm.HclsAt Asm.A (17 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (17 : Fin 97) 0 [(0, 368), (368, 850), (1218, 558), (1776, 584), (2360, 503), (2863, 542), (3405, 528), (3933, 450), (4383, 430), (4813, 724), (5537, 732), (6269, 746), (7015, 499), (7514, 419), (7933, 521), (8454, 705), (9159, 432), (9591, 665), (10256, 249), (10505, 636), (11141, 621), (11762, 739), (12501, 692), (13193, 488), (13681, 686), (14367, 536), (14903, 555), (15458, 632), (16090, 317), (16407, 951), (17358, 538), (17896, 565), (18461, 499), (18960, 522), (19482, 670), (20152, 387), (20539, 675), (21214, 459), (21673, 609), (22282, 583), (22865, 493), (23358, 369), (23727, 755), (24482, 337), (24819, 816), (25635, 494), (26129, 678), (26807, 558), (27365, 536), (27901, 555), (28456, 403), (28859, 634), (29493, 450), (29943, 404), (30347, 498), (30845, 474), (31319, 352)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k17_0_0
    · exact k17_0_1
    · exact k17_0_2
    · exact k17_0_3
    · exact k17_0_4
    · exact k17_0_5
    · exact k17_0_6
    · exact k17_0_7
    · exact k17_0_8
    · exact k17_0_9
    · exact k17_0_10
    · exact k17_0_11
    · exact k17_0_12
    · exact k17_0_13
    · exact k17_0_14
    · exact k17_0_15
    · exact k17_0_16
    · exact k17_0_17
    · exact k17_0_18
    · exact k17_0_19
    · exact k17_0_20
    · exact k17_0_21
    · exact k17_0_22
    · exact k17_0_23
    · exact k17_0_24
    · exact k17_0_25
    · exact k17_0_26
    · exact k17_0_27
    · exact k17_0_28
    · exact k17_0_29
    · exact k17_0_30
    · exact k17_0_31
    · exact k17_0_32
    · exact k17_0_33
    · exact k17_0_34
    · exact k17_0_35
    · exact k17_0_36
    · exact k17_0_37
    · exact k17_0_38
    · exact k17_0_39
    · exact k17_0_40
    · exact k17_0_41
    · exact k17_0_42
    · exact k17_0_43
    · exact k17_0_44
    · exact k17_0_45
    · exact k17_0_46
    · exact k17_0_47
    · exact k17_0_48
    · exact k17_0_49
    · exact k17_0_50
    · exact k17_0_51
    · exact k17_0_52
    · exact k17_0_53
    · exact k17_0_54
    · exact k17_0_55
    · exact k17_0_56
  · refine Asm.hclsAt_of_cover Asm.A (17 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k17_1_0
  · refine Asm.hclsAt_of_cover Asm.A (17 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k17_2_0
  · refine Asm.hclsAt_of_cover Asm.A (17 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k17_3_0
  · refine Asm.hclsAt_of_cover Asm.A (17 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k17_4_0
  · refine Asm.hclsAt_of_cover Asm.A (17 : Fin 97) 5 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k17_5_0

end CFSG.LeanEval.Ore.Fi23S
