module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K71_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K71_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K71_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K71_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K71_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K71_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K71_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K71_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K71_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K71_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K71_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K71_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K71_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K71_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K71_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K71_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K71_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K71_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K71_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K71_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K71_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K71_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K71_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K71_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_71 : ∀ i < 6, Asm.HclsAt Asm.A (71 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (71 : Fin 97) 0 [(0, 1736), (1736, 1736), (3472, 1736), (5208, 1736), (6944, 1736), (8680, 1736), (10416, 1736), (12152, 1736), (13888, 1736), (15624, 1736), (17360, 1736), (19096, 1736), (20832, 1736), (22568, 1736), (24304, 1736), (26040, 1736), (27776, 1736), (29512, 1736), (31248, 423)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k71_0_0
    · exact k71_0_1
    · exact k71_0_2
    · exact k71_0_3
    · exact k71_0_4
    · exact k71_0_5
    · exact k71_0_6
    · exact k71_0_7
    · exact k71_0_8
    · exact k71_0_9
    · exact k71_0_10
    · exact k71_0_11
    · exact k71_0_12
    · exact k71_0_13
    · exact k71_0_14
    · exact k71_0_15
    · exact k71_0_16
    · exact k71_0_17
    · exact k71_0_18
  · refine Asm.hclsAt_of_cover Asm.A (71 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k71_1_0
  · refine Asm.hclsAt_of_cover Asm.A (71 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k71_2_0
  · refine Asm.hclsAt_of_cover Asm.A (71 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k71_3_0
  · refine Asm.hclsAt_of_cover Asm.A (71 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k71_4_0
  · refine Asm.hclsAt_of_cover Asm.A (71 : Fin 97) 5 [(0, 4)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k71_5_0

end CFSG.LeanEval.Ore.Fi23S
