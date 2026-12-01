module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K46_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K46_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K46_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K46_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K46_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K46_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K46_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K46_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K46_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K46_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K46_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K46_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K46_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K46_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K46_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_46 : ∀ i < 6, Asm.HclsAt Asm.A (46 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (46 : Fin 97) 0 [(0, 4029), (4029, 4068), (8097, 2499), (10596, 2499), (13095, 3164), (16259, 3354), (19613, 4486), (24099, 1931), (26030, 2674), (28704, 2967)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k46_0_0
    · exact k46_0_1
    · exact k46_0_2
    · exact k46_0_3
    · exact k46_0_4
    · exact k46_0_5
    · exact k46_0_6
    · exact k46_0_7
    · exact k46_0_8
    · exact k46_0_9
  · refine Asm.hclsAt_of_cover Asm.A (46 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k46_1_0
  · refine Asm.hclsAt_of_cover Asm.A (46 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k46_2_0
  · refine Asm.hclsAt_of_cover Asm.A (46 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k46_3_0
  · refine Asm.hclsAt_of_cover Asm.A (46 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k46_4_0
  · refine Asm.hclsAt_of_cover Asm.A (46 : Fin 97) 5 [(0, 4)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k46_5_0

end CFSG.LeanEval.Ore.Fi23S
