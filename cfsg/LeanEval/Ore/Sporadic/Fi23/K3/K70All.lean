module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_20
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_21
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_22
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_23
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_24
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_25
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_26
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_27
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_28
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_29
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_30
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_31
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_32
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_33
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_34
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_35
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_36
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_37
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_38
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_39
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_40
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_41
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_42
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_43
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_44
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_45
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_46
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_0_47
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K70_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_70 : ∀ i < 6, Asm.HclsAt Asm.A (70 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (70 : Fin 97) 0 [(0, 485), (485, 417), (902, 686), (1588, 709), (2297, 740), (3037, 612), (3649, 671), (4320, 416), (4736, 645), (5381, 525), (5906, 650), (6556, 569), (7125, 626), (7751, 840), (8591, 789), (9380, 719), (10099, 521), (10620, 577), (11197, 876), (12073, 806), (12879, 648), (13527, 726), (14253, 737), (14990, 580), (15570, 627), (16197, 602), (16799, 732), (17531, 588), (18119, 568), (18687, 593), (19280, 597), (19877, 725), (20602, 832), (21434, 590), (22024, 746), (22770, 792), (23562, 583), (24145, 957), (25102, 602), (25704, 749), (26453, 853), (27306, 558), (27864, 719), (28583, 783), (29366, 539), (29905, 699), (30604, 770), (31374, 297)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k70_0_0
    · exact k70_0_1
    · exact k70_0_2
    · exact k70_0_3
    · exact k70_0_4
    · exact k70_0_5
    · exact k70_0_6
    · exact k70_0_7
    · exact k70_0_8
    · exact k70_0_9
    · exact k70_0_10
    · exact k70_0_11
    · exact k70_0_12
    · exact k70_0_13
    · exact k70_0_14
    · exact k70_0_15
    · exact k70_0_16
    · exact k70_0_17
    · exact k70_0_18
    · exact k70_0_19
    · exact k70_0_20
    · exact k70_0_21
    · exact k70_0_22
    · exact k70_0_23
    · exact k70_0_24
    · exact k70_0_25
    · exact k70_0_26
    · exact k70_0_27
    · exact k70_0_28
    · exact k70_0_29
    · exact k70_0_30
    · exact k70_0_31
    · exact k70_0_32
    · exact k70_0_33
    · exact k70_0_34
    · exact k70_0_35
    · exact k70_0_36
    · exact k70_0_37
    · exact k70_0_38
    · exact k70_0_39
    · exact k70_0_40
    · exact k70_0_41
    · exact k70_0_42
    · exact k70_0_43
    · exact k70_0_44
    · exact k70_0_45
    · exact k70_0_46
    · exact k70_0_47
  · refine Asm.hclsAt_of_cover Asm.A (70 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k70_1_0
  · refine Asm.hclsAt_of_cover Asm.A (70 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k70_2_0
  · refine Asm.hclsAt_of_cover Asm.A (70 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k70_3_0
  · refine Asm.hclsAt_of_cover Asm.A (70 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k70_4_0
  · refine Asm.hclsAt_of_cover Asm.A (70 : Fin 97) 5 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k70_5_0

end CFSG.LeanEval.Ore.Fi23S
