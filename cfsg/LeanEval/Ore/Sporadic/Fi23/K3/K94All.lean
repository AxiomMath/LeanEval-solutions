module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K94_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K94_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K94_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K94_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K94_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K94_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K94_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K94_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K94_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K94_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K94_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K94_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K94_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K94_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K94_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K94_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K94_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K94_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K94_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K94_0_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K94_0_20
public import LeanEval.Ore.Sporadic.Fi23.K3.K94_0_21
public import LeanEval.Ore.Sporadic.Fi23.K3.K94_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K94_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K94_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K94_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K94_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_94 : ∀ i < 6, Asm.HclsAt Asm.A (94 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (94 : Fin 97) 0 [(0, 848), (848, 1168), (2016, 1249), (3265, 606), (3871, 1049), (4920, 1578), (6498, 1872), (8370, 2276), (10646, 2154), (12800, 1230), (14030, 1821), (15851, 1026), (16877, 1708), (18585, 1297), (19882, 1506), (21388, 1759), (23147, 1524), (24671, 1386), (26057, 1062), (27119, 1659), (28778, 1135), (29913, 1758)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k94_0_0
    · exact k94_0_1
    · exact k94_0_2
    · exact k94_0_3
    · exact k94_0_4
    · exact k94_0_5
    · exact k94_0_6
    · exact k94_0_7
    · exact k94_0_8
    · exact k94_0_9
    · exact k94_0_10
    · exact k94_0_11
    · exact k94_0_12
    · exact k94_0_13
    · exact k94_0_14
    · exact k94_0_15
    · exact k94_0_16
    · exact k94_0_17
    · exact k94_0_18
    · exact k94_0_19
    · exact k94_0_20
    · exact k94_0_21
  · refine Asm.hclsAt_of_cover Asm.A (94 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k94_1_0
  · refine Asm.hclsAt_of_cover Asm.A (94 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k94_2_0
  · refine Asm.hclsAt_of_cover Asm.A (94 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k94_3_0
  · refine Asm.hclsAt_of_cover Asm.A (94 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k94_4_0
  · refine Asm.hclsAt_of_cover Asm.A (94 : Fin 97) 5 [(0, 4)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k94_5_0

end CFSG.LeanEval.Ore.Fi23S
