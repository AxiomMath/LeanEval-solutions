module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_20
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_21
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_22
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_23
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_24
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_25
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_26
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_27
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_28
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_0_29
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K45_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_45 : ∀ i < 6, Asm.HclsAt Asm.A (45 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (45 : Fin 97) 0 [(0, 921), (921, 827), (1748, 998), (2746, 616), (3362, 1308), (4670, 765), (5435, 1227), (6662, 1031), (7693, 572), (8265, 841), (9106, 913), (10019, 999), (11018, 722), (11740, 619), (12359, 751), (13110, 924), (14034, 997), (15031, 1651), (16682, 1243), (17925, 1249), (19174, 1782), (20956, 2665), (23621, 878), (24499, 1044), (25543, 812), (26355, 996), (27351, 1548), (28899, 1319), (30218, 1380), (31598, 73)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k45_0_0
    · exact k45_0_1
    · exact k45_0_2
    · exact k45_0_3
    · exact k45_0_4
    · exact k45_0_5
    · exact k45_0_6
    · exact k45_0_7
    · exact k45_0_8
    · exact k45_0_9
    · exact k45_0_10
    · exact k45_0_11
    · exact k45_0_12
    · exact k45_0_13
    · exact k45_0_14
    · exact k45_0_15
    · exact k45_0_16
    · exact k45_0_17
    · exact k45_0_18
    · exact k45_0_19
    · exact k45_0_20
    · exact k45_0_21
    · exact k45_0_22
    · exact k45_0_23
    · exact k45_0_24
    · exact k45_0_25
    · exact k45_0_26
    · exact k45_0_27
    · exact k45_0_28
    · exact k45_0_29
  · refine Asm.hclsAt_of_cover Asm.A (45 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k45_1_0
  · refine Asm.hclsAt_of_cover Asm.A (45 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k45_2_0
  · refine Asm.hclsAt_of_cover Asm.A (45 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k45_3_0
  · refine Asm.hclsAt_of_cover Asm.A (45 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k45_4_0
  · refine Asm.hclsAt_of_cover Asm.A (45 : Fin 97) 5 [(0, 4)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k45_5_0

end CFSG.LeanEval.Ore.Fi23S
