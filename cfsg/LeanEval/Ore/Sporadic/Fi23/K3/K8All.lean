module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_20
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_21
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_22
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_23
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_24
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_25
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_26
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_27
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_28
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_29
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_30
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_31
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_32
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_33
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_34
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_35
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_36
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_37
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_38
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_39
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_0_40
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K8_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_8 : ∀ i < 6, Asm.HclsAt Asm.A (8 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (8 : Fin 97) 0 [(0, 416), (416, 615), (1031, 696), (1727, 1078), (2805, 811), (3616, 954), (4570, 973), (5543, 816), (6359, 755), (7114, 999), (8113, 1150), (9263, 472), (9735, 696), (10431, 767), (11198, 803), (12001, 396), (12397, 818), (13215, 721), (13936, 472), (14408, 1249), (15657, 864), (16521, 474), (16995, 394), (17389, 774), (18163, 1062), (19225, 436), (19661, 938), (20599, 509), (21108, 1074), (22182, 1036), (23218, 611), (23829, 354), (24183, 1254), (25437, 787), (26224, 760), (26984, 878), (27862, 632), (28494, 888), (29382, 1249), (30631, 995), (31626, 45)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k8_0_0
    · exact k8_0_1
    · exact k8_0_2
    · exact k8_0_3
    · exact k8_0_4
    · exact k8_0_5
    · exact k8_0_6
    · exact k8_0_7
    · exact k8_0_8
    · exact k8_0_9
    · exact k8_0_10
    · exact k8_0_11
    · exact k8_0_12
    · exact k8_0_13
    · exact k8_0_14
    · exact k8_0_15
    · exact k8_0_16
    · exact k8_0_17
    · exact k8_0_18
    · exact k8_0_19
    · exact k8_0_20
    · exact k8_0_21
    · exact k8_0_22
    · exact k8_0_23
    · exact k8_0_24
    · exact k8_0_25
    · exact k8_0_26
    · exact k8_0_27
    · exact k8_0_28
    · exact k8_0_29
    · exact k8_0_30
    · exact k8_0_31
    · exact k8_0_32
    · exact k8_0_33
    · exact k8_0_34
    · exact k8_0_35
    · exact k8_0_36
    · exact k8_0_37
    · exact k8_0_38
    · exact k8_0_39
    · exact k8_0_40
  · refine Asm.hclsAt_of_cover Asm.A (8 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k8_1_0
  · refine Asm.hclsAt_of_cover Asm.A (8 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k8_2_0
  · refine Asm.hclsAt_of_cover Asm.A (8 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k8_3_0
  · refine Asm.hclsAt_of_cover Asm.A (8 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k8_4_0
  · refine Asm.hclsAt_of_cover Asm.A (8 : Fin 97) 5 [(0, 4)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k8_5_0

end CFSG.LeanEval.Ore.Fi23S
