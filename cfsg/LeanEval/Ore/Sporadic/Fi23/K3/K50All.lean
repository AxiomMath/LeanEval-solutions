module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K50_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K50_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K50_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K50_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K50_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K50_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K50_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K50_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K50_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K50_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K50_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K50_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K50_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K50_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K50_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K50_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K50_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K50_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K50_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K50_0_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K50_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K50_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K50_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K50_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K50_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_50 : ∀ i < 6, Asm.HclsAt Asm.A (50 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (50 : Fin 97) 0 [(0, 1249), (1249, 1113), (2362, 1847), (4209, 2180), (6389, 2499), (8888, 1834), (10722, 1254), (11976, 714), (12690, 1236), (13926, 1587), (15513, 1249), (16762, 1826), (18588, 1328), (19916, 1582), (21498, 2385), (23883, 1397), (25280, 2161), (27441, 1249), (28690, 2442), (31132, 539)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k50_0_0
    · exact k50_0_1
    · exact k50_0_2
    · exact k50_0_3
    · exact k50_0_4
    · exact k50_0_5
    · exact k50_0_6
    · exact k50_0_7
    · exact k50_0_8
    · exact k50_0_9
    · exact k50_0_10
    · exact k50_0_11
    · exact k50_0_12
    · exact k50_0_13
    · exact k50_0_14
    · exact k50_0_15
    · exact k50_0_16
    · exact k50_0_17
    · exact k50_0_18
    · exact k50_0_19
  · refine Asm.hclsAt_of_cover Asm.A (50 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k50_1_0
  · refine Asm.hclsAt_of_cover Asm.A (50 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k50_2_0
  · refine Asm.hclsAt_of_cover Asm.A (50 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k50_3_0
  · refine Asm.hclsAt_of_cover Asm.A (50 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k50_4_0
  · refine Asm.hclsAt_of_cover Asm.A (50 : Fin 97) 5 [(0, 4)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k50_5_0

end CFSG.LeanEval.Ore.Fi23S
