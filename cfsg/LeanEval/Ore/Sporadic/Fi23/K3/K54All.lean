module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_20
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_21
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_22
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_23
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_24
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_25
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_26
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_27
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_28
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_29
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_30
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_31
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_32
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_33
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_34
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_35
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_36
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_37
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_38
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_39
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_40
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_41
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_42
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_43
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_44
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_45
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_46
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_0_47
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K54_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_54 : ∀ i < 6, Asm.HclsAt Asm.A (54 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (54 : Fin 97) 0 [(0, 384), (384, 410), (794, 610), (1404, 566), (1970, 711), (2681, 604), (3285, 572), (3857, 456), (4313, 287), (4600, 394), (4994, 699), (5693, 550), (6243, 872), (7115, 1349), (8464, 648), (9112, 591), (9703, 1069), (10772, 708), (11480, 548), (12028, 698), (12726, 665), (13391, 590), (13981, 654), (14635, 573), (15208, 785), (15993, 888), (16881, 414), (17295, 943), (18238, 726), (18964, 843), (19807, 838), (20645, 1169), (21814, 718), (22532, 871), (23403, 490), (23893, 512), (24405, 574), (24979, 705), (25684, 601), (26285, 558), (26843, 743), (27586, 520), (28106, 669), (28775, 319), (29094, 618), (29712, 1139), (30851, 302), (31153, 518)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k54_0_0
    · exact k54_0_1
    · exact k54_0_2
    · exact k54_0_3
    · exact k54_0_4
    · exact k54_0_5
    · exact k54_0_6
    · exact k54_0_7
    · exact k54_0_8
    · exact k54_0_9
    · exact k54_0_10
    · exact k54_0_11
    · exact k54_0_12
    · exact k54_0_13
    · exact k54_0_14
    · exact k54_0_15
    · exact k54_0_16
    · exact k54_0_17
    · exact k54_0_18
    · exact k54_0_19
    · exact k54_0_20
    · exact k54_0_21
    · exact k54_0_22
    · exact k54_0_23
    · exact k54_0_24
    · exact k54_0_25
    · exact k54_0_26
    · exact k54_0_27
    · exact k54_0_28
    · exact k54_0_29
    · exact k54_0_30
    · exact k54_0_31
    · exact k54_0_32
    · exact k54_0_33
    · exact k54_0_34
    · exact k54_0_35
    · exact k54_0_36
    · exact k54_0_37
    · exact k54_0_38
    · exact k54_0_39
    · exact k54_0_40
    · exact k54_0_41
    · exact k54_0_42
    · exact k54_0_43
    · exact k54_0_44
    · exact k54_0_45
    · exact k54_0_46
    · exact k54_0_47
  · refine Asm.hclsAt_of_cover Asm.A (54 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k54_1_0
  · refine Asm.hclsAt_of_cover Asm.A (54 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k54_2_0
  · refine Asm.hclsAt_of_cover Asm.A (54 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k54_3_0
  · refine Asm.hclsAt_of_cover Asm.A (54 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k54_4_0
  · refine Asm.hclsAt_of_cover Asm.A (54 : Fin 97) 5 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k54_5_0

end CFSG.LeanEval.Ore.Fi23S
