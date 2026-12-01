module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K93_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K93_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K93_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K93_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K93_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K93_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K93_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K93_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K93_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K93_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K93_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K93_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K93_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_93 : ∀ i < 6, Asm.HclsAt Asm.A (93 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (93 : Fin 97) 0 [(0, 4115), (4115, 4115), (8230, 4115), (12345, 4115), (16460, 4115), (20575, 4115), (24690, 4115), (28805, 2866)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k93_0_0
    · exact k93_0_1
    · exact k93_0_2
    · exact k93_0_3
    · exact k93_0_4
    · exact k93_0_5
    · exact k93_0_6
    · exact k93_0_7
  · refine Asm.hclsAt_of_cover Asm.A (93 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k93_1_0
  · refine Asm.hclsAt_of_cover Asm.A (93 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k93_2_0
  · refine Asm.hclsAt_of_cover Asm.A (93 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k93_3_0
  · refine Asm.hclsAt_of_cover Asm.A (93 : Fin 97) 4 [(0, 1260)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k93_4_0
  · refine Asm.hclsAt_of_cover Asm.A (93 : Fin 97) 5 [(0, 4)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k93_5_0

end CFSG.LeanEval.Ore.Fi23S
