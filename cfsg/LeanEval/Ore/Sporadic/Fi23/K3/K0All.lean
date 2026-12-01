module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K0_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K0_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K0_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K0_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K0_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K0_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K0_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K0_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K0_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K0_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K0_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K0_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K0_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K0_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K0_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K0_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K0_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K0_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K0_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K0_0_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K0_0_20
public import LeanEval.Ore.Sporadic.Fi23.K3.K0_0_21
public import LeanEval.Ore.Sporadic.Fi23.K3.K0_0_22
public import LeanEval.Ore.Sporadic.Fi23.K3.K0_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K0_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K0_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K0_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K0_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_0 : ∀ i < 6, Asm.HclsAt Asm.A (0 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (0 : Fin 97) 0 [(0, 1474), (1474, 1513), (2987, 1262), (4249, 1590), (5839, 1355), (7194, 1249), (8443, 1199), (9642, 1354), (10996, 1510), (12506, 1312), (13818, 1568), (15386, 1475), (16861, 1263), (18124, 1465), (19589, 1249), (20838, 1583), (22421, 1249), (23670, 1447), (25117, 1268), (26385, 1404), (27789, 1249), (29038, 1401), (30439, 1232)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k0_0_0
    · exact k0_0_1
    · exact k0_0_2
    · exact k0_0_3
    · exact k0_0_4
    · exact k0_0_5
    · exact k0_0_6
    · exact k0_0_7
    · exact k0_0_8
    · exact k0_0_9
    · exact k0_0_10
    · exact k0_0_11
    · exact k0_0_12
    · exact k0_0_13
    · exact k0_0_14
    · exact k0_0_15
    · exact k0_0_16
    · exact k0_0_17
    · exact k0_0_18
    · exact k0_0_19
    · exact k0_0_20
    · exact k0_0_21
    · exact k0_0_22
  · refine Asm.hclsAt_of_cover Asm.A (0 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k0_1_0
  · refine Asm.hclsAt_of_cover Asm.A (0 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k0_2_0
  · refine Asm.hclsAt_of_cover Asm.A (0 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k0_3_0
  · refine Asm.hclsAt_of_cover Asm.A (0 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k0_4_0
  · refine Asm.hclsAt_of_cover Asm.A (0 : Fin 97) 5 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k0_5_0

end CFSG.LeanEval.Ore.Fi23S
