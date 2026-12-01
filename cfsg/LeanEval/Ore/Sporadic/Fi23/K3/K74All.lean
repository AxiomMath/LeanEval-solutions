module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_20
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_21
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_22
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_23
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_24
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_25
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_26
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_27
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_28
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_29
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_30
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_31
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_32
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_33
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_34
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_35
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_36
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_37
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_38
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_39
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_40
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_41
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_42
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_43
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_44
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_45
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_46
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_47
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_48
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_49
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_50
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_51
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_52
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_0_53
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K74_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_74 : ∀ i < 6, Asm.HclsAt Asm.A (74 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (74 : Fin 97) 0 [(0, 540), (540, 265), (805, 413), (1218, 477), (1695, 499), (2194, 207), (2401, 337), (2738, 657), (3395, 418), (3813, 583), (4396, 499), (4895, 799), (5694, 854), (6548, 401), (6949, 878), (7827, 1041), (8868, 573), (9441, 210), (9651, 733), (10384, 768), (11152, 637), (11789, 679), (12468, 436), (12904, 609), (13513, 457), (13970, 579), (14549, 478), (15027, 478), (15505, 433), (15938, 480), (16418, 610), (17028, 457), (17485, 677), (18162, 778), (18940, 213), (19153, 496), (19649, 605), (20254, 499), (20753, 840), (21593, 1010), (22603, 509), (23112, 831), (23943, 451), (24394, 657), (25051, 546), (25597, 661), (26258, 530), (26788, 442), (27230, 1051), (28281, 722), (29003, 509), (29512, 1043), (30555, 653), (31208, 463)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k74_0_0
    · exact k74_0_1
    · exact k74_0_2
    · exact k74_0_3
    · exact k74_0_4
    · exact k74_0_5
    · exact k74_0_6
    · exact k74_0_7
    · exact k74_0_8
    · exact k74_0_9
    · exact k74_0_10
    · exact k74_0_11
    · exact k74_0_12
    · exact k74_0_13
    · exact k74_0_14
    · exact k74_0_15
    · exact k74_0_16
    · exact k74_0_17
    · exact k74_0_18
    · exact k74_0_19
    · exact k74_0_20
    · exact k74_0_21
    · exact k74_0_22
    · exact k74_0_23
    · exact k74_0_24
    · exact k74_0_25
    · exact k74_0_26
    · exact k74_0_27
    · exact k74_0_28
    · exact k74_0_29
    · exact k74_0_30
    · exact k74_0_31
    · exact k74_0_32
    · exact k74_0_33
    · exact k74_0_34
    · exact k74_0_35
    · exact k74_0_36
    · exact k74_0_37
    · exact k74_0_38
    · exact k74_0_39
    · exact k74_0_40
    · exact k74_0_41
    · exact k74_0_42
    · exact k74_0_43
    · exact k74_0_44
    · exact k74_0_45
    · exact k74_0_46
    · exact k74_0_47
    · exact k74_0_48
    · exact k74_0_49
    · exact k74_0_50
    · exact k74_0_51
    · exact k74_0_52
    · exact k74_0_53
  · refine Asm.hclsAt_of_cover Asm.A (74 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k74_1_0
  · refine Asm.hclsAt_of_cover Asm.A (74 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k74_2_0
  · refine Asm.hclsAt_of_cover Asm.A (74 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k74_3_0
  · refine Asm.hclsAt_of_cover Asm.A (74 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k74_4_0
  · refine Asm.hclsAt_of_cover Asm.A (74 : Fin 97) 5 [(0, 4)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k74_5_0

end CFSG.LeanEval.Ore.Fi23S
