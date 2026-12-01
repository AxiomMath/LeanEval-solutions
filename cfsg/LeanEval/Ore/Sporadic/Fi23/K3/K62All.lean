module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K62_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K62_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K62_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K62_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K62_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K62_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K62_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K62_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K62_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K62_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K62_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K62_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K62_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K62_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K62_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K62_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K62_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K62_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K62_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K62_0_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K62_0_20
public import LeanEval.Ore.Sporadic.Fi23.K3.K62_0_21
public import LeanEval.Ore.Sporadic.Fi23.K3.K62_0_22
public import LeanEval.Ore.Sporadic.Fi23.K3.K62_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K62_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K62_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K62_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K62_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_62 : ∀ i < 6, Asm.HclsAt Asm.A (62 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (62 : Fin 97) 0 [(0, 1238), (1238, 957), (2195, 509), (2704, 794), (3498, 1381), (4879, 2018), (6897, 1978), (8875, 2159), (11034, 1640), (12674, 1088), (13762, 837), (14599, 1930), (16529, 997), (17526, 1330), (18856, 1418), (20274, 1231), (21505, 828), (22333, 675), (23008, 1679), (24687, 2002), (26689, 1898), (28587, 1964), (30551, 1120)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k62_0_0
    · exact k62_0_1
    · exact k62_0_2
    · exact k62_0_3
    · exact k62_0_4
    · exact k62_0_5
    · exact k62_0_6
    · exact k62_0_7
    · exact k62_0_8
    · exact k62_0_9
    · exact k62_0_10
    · exact k62_0_11
    · exact k62_0_12
    · exact k62_0_13
    · exact k62_0_14
    · exact k62_0_15
    · exact k62_0_16
    · exact k62_0_17
    · exact k62_0_18
    · exact k62_0_19
    · exact k62_0_20
    · exact k62_0_21
    · exact k62_0_22
  · refine Asm.hclsAt_of_cover Asm.A (62 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k62_1_0
  · refine Asm.hclsAt_of_cover Asm.A (62 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k62_2_0
  · refine Asm.hclsAt_of_cover Asm.A (62 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k62_3_0
  · refine Asm.hclsAt_of_cover Asm.A (62 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k62_4_0
  · refine Asm.hclsAt_of_cover Asm.A (62 : Fin 97) 5 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k62_5_0

end CFSG.LeanEval.Ore.Fi23S
