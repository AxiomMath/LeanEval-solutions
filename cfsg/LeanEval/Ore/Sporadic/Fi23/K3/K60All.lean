module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K60_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K60_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K60_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K60_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K60_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K60_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K60_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K60_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K60_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K60_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K60_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K60_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K60_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K60_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K60_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K60_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K60_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_60 : ∀ i < 6, Asm.HclsAt Asm.A (60 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (60 : Fin 97) 0 [(0, 1913), (1913, 1801), (3714, 2792), (6506, 3762), (10268, 3247), (13515, 3420), (16935, 3022), (19957, 2421), (22378, 2576), (24954, 2185), (27139, 3249), (30388, 1283)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k60_0_0
    · exact k60_0_1
    · exact k60_0_2
    · exact k60_0_3
    · exact k60_0_4
    · exact k60_0_5
    · exact k60_0_6
    · exact k60_0_7
    · exact k60_0_8
    · exact k60_0_9
    · exact k60_0_10
    · exact k60_0_11
  · refine Asm.hclsAt_of_cover Asm.A (60 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k60_1_0
  · refine Asm.hclsAt_of_cover Asm.A (60 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k60_2_0
  · refine Asm.hclsAt_of_cover Asm.A (60 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k60_3_0
  · refine Asm.hclsAt_of_cover Asm.A (60 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k60_4_0
  · refine Asm.hclsAt_of_cover Asm.A (60 : Fin 97) 5 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k60_5_0

end CFSG.LeanEval.Ore.Fi23S
