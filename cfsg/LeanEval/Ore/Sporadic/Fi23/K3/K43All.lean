module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K43_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K43_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K43_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K43_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K43_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K43_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K43_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K43_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K43_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K43_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K43_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K43_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K43_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K43_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K43_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K43_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K43_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K43_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_43 : ∀ i < 6, Asm.HclsAt Asm.A (43 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (43 : Fin 97) 0 [(0, 2499), (2499, 4034), (6533, 2872), (9405, 2287), (11692, 2859), (14551, 2090), (16641, 2708), (19349, 1839), (21188, 1999), (23187, 2402), (25589, 1854), (27443, 2390), (29833, 1838)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k43_0_0
    · exact k43_0_1
    · exact k43_0_2
    · exact k43_0_3
    · exact k43_0_4
    · exact k43_0_5
    · exact k43_0_6
    · exact k43_0_7
    · exact k43_0_8
    · exact k43_0_9
    · exact k43_0_10
    · exact k43_0_11
    · exact k43_0_12
  · refine Asm.hclsAt_of_cover Asm.A (43 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k43_1_0
  · refine Asm.hclsAt_of_cover Asm.A (43 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k43_2_0
  · refine Asm.hclsAt_of_cover Asm.A (43 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k43_3_0
  · refine Asm.hclsAt_of_cover Asm.A (43 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k43_4_0
  · refine Asm.hclsAt_of_cover Asm.A (43 : Fin 97) 5 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k43_5_0

end CFSG.LeanEval.Ore.Fi23S
