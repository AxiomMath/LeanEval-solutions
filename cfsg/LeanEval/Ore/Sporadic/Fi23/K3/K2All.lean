module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K2_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K2_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K2_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K2_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K2_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K2_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K2_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K2_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K2_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K2_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K2_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K2_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K2_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K2_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K2_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K2_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_2 : ∀ i < 6, Asm.HclsAt Asm.A (2 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (2 : Fin 97) 0 [(0, 3086), (3086, 3086), (6172, 3086), (9258, 3086), (12344, 3086), (15430, 3086), (18516, 3086), (21602, 3086), (24688, 3086), (27774, 3086), (30860, 811)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k2_0_0
    · exact k2_0_1
    · exact k2_0_2
    · exact k2_0_3
    · exact k2_0_4
    · exact k2_0_5
    · exact k2_0_6
    · exact k2_0_7
    · exact k2_0_8
    · exact k2_0_9
    · exact k2_0_10
  · refine Asm.hclsAt_of_cover Asm.A (2 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k2_1_0
  · refine Asm.hclsAt_of_cover Asm.A (2 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k2_2_0
  · refine Asm.hclsAt_of_cover Asm.A (2 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k2_3_0
  · refine Asm.hclsAt_of_cover Asm.A (2 : Fin 97) 4 [(0, 1260)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k2_4_0
  · refine Asm.hclsAt_of_cover Asm.A (2 : Fin 97) 5 [(0, 4)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k2_5_0

end CFSG.LeanEval.Ore.Fi23S
