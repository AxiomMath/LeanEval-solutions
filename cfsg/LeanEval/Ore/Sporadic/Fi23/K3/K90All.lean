module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K90_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K90_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K90_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K90_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K90_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K90_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K90_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K90_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K90_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K90_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K90_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K90_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K90_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K90_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K90_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K90_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_90 : ∀ i < 6, Asm.HclsAt Asm.A (90 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (90 : Fin 97) 0 [(0, 2020), (2020, 3461), (5481, 3052), (8533, 2583), (11116, 2745), (13861, 3749), (17610, 3104), (20714, 2807), (23521, 2947), (26468, 2999), (29467, 2204)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k90_0_0
    · exact k90_0_1
    · exact k90_0_2
    · exact k90_0_3
    · exact k90_0_4
    · exact k90_0_5
    · exact k90_0_6
    · exact k90_0_7
    · exact k90_0_8
    · exact k90_0_9
    · exact k90_0_10
  · refine Asm.hclsAt_of_cover Asm.A (90 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k90_1_0
  · refine Asm.hclsAt_of_cover Asm.A (90 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k90_2_0
  · refine Asm.hclsAt_of_cover Asm.A (90 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k90_3_0
  · refine Asm.hclsAt_of_cover Asm.A (90 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k90_4_0
  · refine Asm.hclsAt_of_cover Asm.A (90 : Fin 97) 5 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k90_5_0

end CFSG.LeanEval.Ore.Fi23S
