module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K38_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K38_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K38_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K38_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K38_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K38_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K38_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K38_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K38_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K38_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K38_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K38_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K38_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K38_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K38_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_38 : ∀ i < 6, Asm.HclsAt Asm.A (38 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (38 : Fin 97) 0 [(0, 2189), (2189, 1889), (4078, 2830), (6908, 1999), (8907, 4307), (13214, 3249), (16463, 6669), (23132, 2950), (26082, 2249), (28331, 3340)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k38_0_0
    · exact k38_0_1
    · exact k38_0_2
    · exact k38_0_3
    · exact k38_0_4
    · exact k38_0_5
    · exact k38_0_6
    · exact k38_0_7
    · exact k38_0_8
    · exact k38_0_9
  · refine Asm.hclsAt_of_cover Asm.A (38 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k38_1_0
  · refine Asm.hclsAt_of_cover Asm.A (38 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k38_2_0
  · refine Asm.hclsAt_of_cover Asm.A (38 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k38_3_0
  · refine Asm.hclsAt_of_cover Asm.A (38 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k38_4_0
  · refine Asm.hclsAt_of_cover Asm.A (38 : Fin 97) 5 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k38_5_0

end CFSG.LeanEval.Ore.Fi23S
