module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_20
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_21
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_22
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_23
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_24
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_25
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_26
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_27
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_28
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_29
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_30
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_31
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_32
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_33
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_34
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_35
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_36
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_37
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_38
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_39
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_40
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_41
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_42
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_43
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_44
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_45
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_46
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_47
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_0_48
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K88_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_88 : ∀ i < 6, Asm.HclsAt Asm.A (88 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (88 : Fin 97) 0 [(0, 529), (529, 670), (1199, 499), (1698, 528), (2226, 356), (2582, 528), (3110, 433), (3543, 769), (4312, 361), (4673, 776), (5449, 752), (6201, 885), (7086, 497), (7583, 650), (8233, 822), (9055, 704), (9759, 835), (10594, 629), (11223, 532), (11755, 728), (12483, 518), (13001, 640), (13641, 749), (14390, 499), (14889, 762), (15651, 603), (16254, 605), (16859, 749), (17608, 787), (18395, 663), (19058, 636), (19694, 523), (20217, 468), (20685, 717), (21402, 768), (22170, 890), (23060, 787), (23847, 544), (24391, 562), (24953, 583), (25536, 787), (26323, 718), (27041, 618), (27659, 575), (28234, 701), (28935, 807), (29742, 851), (30593, 632), (31225, 446)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k88_0_0
    · exact k88_0_1
    · exact k88_0_2
    · exact k88_0_3
    · exact k88_0_4
    · exact k88_0_5
    · exact k88_0_6
    · exact k88_0_7
    · exact k88_0_8
    · exact k88_0_9
    · exact k88_0_10
    · exact k88_0_11
    · exact k88_0_12
    · exact k88_0_13
    · exact k88_0_14
    · exact k88_0_15
    · exact k88_0_16
    · exact k88_0_17
    · exact k88_0_18
    · exact k88_0_19
    · exact k88_0_20
    · exact k88_0_21
    · exact k88_0_22
    · exact k88_0_23
    · exact k88_0_24
    · exact k88_0_25
    · exact k88_0_26
    · exact k88_0_27
    · exact k88_0_28
    · exact k88_0_29
    · exact k88_0_30
    · exact k88_0_31
    · exact k88_0_32
    · exact k88_0_33
    · exact k88_0_34
    · exact k88_0_35
    · exact k88_0_36
    · exact k88_0_37
    · exact k88_0_38
    · exact k88_0_39
    · exact k88_0_40
    · exact k88_0_41
    · exact k88_0_42
    · exact k88_0_43
    · exact k88_0_44
    · exact k88_0_45
    · exact k88_0_46
    · exact k88_0_47
    · exact k88_0_48
  · refine Asm.hclsAt_of_cover Asm.A (88 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k88_1_0
  · refine Asm.hclsAt_of_cover Asm.A (88 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k88_2_0
  · refine Asm.hclsAt_of_cover Asm.A (88 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k88_3_0
  · refine Asm.hclsAt_of_cover Asm.A (88 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k88_4_0
  · refine Asm.hclsAt_of_cover Asm.A (88 : Fin 97) 5 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k88_5_0

end CFSG.LeanEval.Ore.Fi23S
