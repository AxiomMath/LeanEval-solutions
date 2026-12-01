module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_20
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_21
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_22
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_23
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_24
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_25
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_26
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_27
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_28
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_29
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_30
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_31
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_32
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_33
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_34
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_35
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_36
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_37
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_38
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_0_39
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K39_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_39 : ∀ i < 6, Asm.HclsAt Asm.A (39 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (39 : Fin 97) 0 [(0, 499), (499, 652), (1151, 624), (1775, 812), (2587, 806), (3393, 727), (4120, 715), (4835, 558), (5393, 684), (6077, 704), (6781, 641), (7422, 885), (8307, 810), (9117, 934), (10051, 746), (10797, 615), (11412, 805), (12217, 749), (12966, 770), (13736, 859), (14595, 787), (15382, 989), (16371, 999), (17370, 782), (18152, 1028), (19180, 669), (19849, 847), (20696, 596), (21292, 999), (22291, 924), (23215, 946), (24161, 749), (24910, 886), (25796, 881), (26677, 830), (27507, 902), (28409, 1046), (29455, 822), (30277, 814), (31091, 580)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k39_0_0
    · exact k39_0_1
    · exact k39_0_2
    · exact k39_0_3
    · exact k39_0_4
    · exact k39_0_5
    · exact k39_0_6
    · exact k39_0_7
    · exact k39_0_8
    · exact k39_0_9
    · exact k39_0_10
    · exact k39_0_11
    · exact k39_0_12
    · exact k39_0_13
    · exact k39_0_14
    · exact k39_0_15
    · exact k39_0_16
    · exact k39_0_17
    · exact k39_0_18
    · exact k39_0_19
    · exact k39_0_20
    · exact k39_0_21
    · exact k39_0_22
    · exact k39_0_23
    · exact k39_0_24
    · exact k39_0_25
    · exact k39_0_26
    · exact k39_0_27
    · exact k39_0_28
    · exact k39_0_29
    · exact k39_0_30
    · exact k39_0_31
    · exact k39_0_32
    · exact k39_0_33
    · exact k39_0_34
    · exact k39_0_35
    · exact k39_0_36
    · exact k39_0_37
    · exact k39_0_38
    · exact k39_0_39
  · refine Asm.hclsAt_of_cover Asm.A (39 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k39_1_0
  · refine Asm.hclsAt_of_cover Asm.A (39 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k39_2_0
  · refine Asm.hclsAt_of_cover Asm.A (39 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k39_3_0
  · refine Asm.hclsAt_of_cover Asm.A (39 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k39_4_0
  · refine Asm.hclsAt_of_cover Asm.A (39 : Fin 97) 5 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k39_5_0

end CFSG.LeanEval.Ore.Fi23S
