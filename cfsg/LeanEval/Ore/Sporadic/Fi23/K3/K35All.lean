module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_20
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_21
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_22
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_23
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_24
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_25
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_26
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_27
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_28
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_29
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_30
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_31
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_32
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_33
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_34
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_35
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_36
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_37
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_38
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_39
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_40
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_41
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_42
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_43
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_44
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_45
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_0_46
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K35_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_35 : ∀ i < 6, Asm.HclsAt Asm.A (35 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (35 : Fin 97) 0 [(0, 685), (685, 685), (1370, 685), (2055, 685), (2740, 685), (3425, 685), (4110, 685), (4795, 685), (5480, 685), (6165, 685), (6850, 685), (7535, 685), (8220, 685), (8905, 685), (9590, 685), (10275, 685), (10960, 685), (11645, 685), (12330, 685), (13015, 685), (13700, 685), (14385, 685), (15070, 685), (15755, 685), (16440, 685), (17125, 685), (17810, 685), (18495, 685), (19180, 685), (19865, 685), (20550, 685), (21235, 685), (21920, 685), (22605, 685), (23290, 685), (23975, 685), (24660, 685), (25345, 685), (26030, 685), (26715, 685), (27400, 685), (28085, 685), (28770, 685), (29455, 685), (30140, 685), (30825, 685), (31510, 161)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k35_0_0
    · exact k35_0_1
    · exact k35_0_2
    · exact k35_0_3
    · exact k35_0_4
    · exact k35_0_5
    · exact k35_0_6
    · exact k35_0_7
    · exact k35_0_8
    · exact k35_0_9
    · exact k35_0_10
    · exact k35_0_11
    · exact k35_0_12
    · exact k35_0_13
    · exact k35_0_14
    · exact k35_0_15
    · exact k35_0_16
    · exact k35_0_17
    · exact k35_0_18
    · exact k35_0_19
    · exact k35_0_20
    · exact k35_0_21
    · exact k35_0_22
    · exact k35_0_23
    · exact k35_0_24
    · exact k35_0_25
    · exact k35_0_26
    · exact k35_0_27
    · exact k35_0_28
    · exact k35_0_29
    · exact k35_0_30
    · exact k35_0_31
    · exact k35_0_32
    · exact k35_0_33
    · exact k35_0_34
    · exact k35_0_35
    · exact k35_0_36
    · exact k35_0_37
    · exact k35_0_38
    · exact k35_0_39
    · exact k35_0_40
    · exact k35_0_41
    · exact k35_0_42
    · exact k35_0_43
    · exact k35_0_44
    · exact k35_0_45
    · exact k35_0_46
  · refine Asm.hclsAt_of_cover Asm.A (35 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k35_1_0
  · refine Asm.hclsAt_of_cover Asm.A (35 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k35_2_0
  · refine Asm.hclsAt_of_cover Asm.A (35 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k35_3_0
  · refine Asm.hclsAt_of_cover Asm.A (35 : Fin 97) 4 [(0, 1260)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k35_4_0
  · refine Asm.hclsAt_of_cover Asm.A (35 : Fin 97) 5 [(0, 4)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k35_5_0

end CFSG.LeanEval.Ore.Fi23S
