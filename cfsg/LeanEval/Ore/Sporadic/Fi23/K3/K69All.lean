module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K69_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K69_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K69_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K69_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K69_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K69_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K69_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K69_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K69_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K69_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K69_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K69_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K69_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K69_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K69_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K69_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K69_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K69_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K69_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_69 : ∀ i < 6, Asm.HclsAt Asm.A (69 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (69 : Fin 97) 0 [(0, 1772), (1772, 1323), (3095, 1749), (4844, 2288), (7132, 3102), (10234, 1986), (12220, 2999), (15219, 2125), (17344, 2155), (19499, 3110), (22609, 1738), (24347, 1333), (25680, 2999), (28679, 2992)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k69_0_0
    · exact k69_0_1
    · exact k69_0_2
    · exact k69_0_3
    · exact k69_0_4
    · exact k69_0_5
    · exact k69_0_6
    · exact k69_0_7
    · exact k69_0_8
    · exact k69_0_9
    · exact k69_0_10
    · exact k69_0_11
    · exact k69_0_12
    · exact k69_0_13
  · refine Asm.hclsAt_of_cover Asm.A (69 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k69_1_0
  · refine Asm.hclsAt_of_cover Asm.A (69 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k69_2_0
  · refine Asm.hclsAt_of_cover Asm.A (69 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k69_3_0
  · refine Asm.hclsAt_of_cover Asm.A (69 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k69_4_0
  · refine Asm.hclsAt_of_cover Asm.A (69 : Fin 97) 5 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k69_5_0

end CFSG.LeanEval.Ore.Fi23S
