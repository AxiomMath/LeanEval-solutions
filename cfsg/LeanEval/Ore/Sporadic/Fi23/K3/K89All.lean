module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K89_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K89_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K89_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K89_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K89_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K89_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K89_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K89_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K89_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K89_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K89_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K89_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_89 : ∀ i < 6, Asm.HclsAt Asm.A (89 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (89 : Fin 97) 0 [(0, 3249), (3249, 4389), (7638, 5220), (12858, 5506), (18364, 4999), (23363, 4999), (28362, 3309)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k89_0_0
    · exact k89_0_1
    · exact k89_0_2
    · exact k89_0_3
    · exact k89_0_4
    · exact k89_0_5
    · exact k89_0_6
  · refine Asm.hclsAt_of_cover Asm.A (89 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k89_1_0
  · refine Asm.hclsAt_of_cover Asm.A (89 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k89_2_0
  · refine Asm.hclsAt_of_cover Asm.A (89 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k89_3_0
  · refine Asm.hclsAt_of_cover Asm.A (89 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k89_4_0
  · refine Asm.hclsAt_of_cover Asm.A (89 : Fin 97) 5 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k89_5_0

end CFSG.LeanEval.Ore.Fi23S
