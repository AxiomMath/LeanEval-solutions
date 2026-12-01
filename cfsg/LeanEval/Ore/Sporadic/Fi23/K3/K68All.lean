module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_20
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_21
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_22
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_23
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_24
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_25
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_26
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_27
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_28
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_29
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_0_30
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_20
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_21
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_22
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_23
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_24
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_25
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_26
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_27
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_28
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_4_29
public import LeanEval.Ore.Sporadic.Fi23.K3.K68_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_68 : ∀ i < 6, Asm.HclsAt Asm.A (68 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (68 : Fin 97) 0 [(0, 1028), (1028, 1028), (2056, 1028), (3084, 1028), (4112, 1028), (5140, 1028), (6168, 1028), (7196, 1028), (8224, 1028), (9252, 1028), (10280, 1028), (11308, 1028), (12336, 1028), (13364, 1028), (14392, 1028), (15420, 1028), (16448, 1028), (17476, 1028), (18504, 1028), (19532, 1028), (20560, 1028), (21588, 1028), (22616, 1028), (23644, 1028), (24672, 1028), (25700, 1028), (26728, 1028), (27756, 1028), (28784, 1028), (29812, 1028), (30840, 831)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k68_0_0
    · exact k68_0_1
    · exact k68_0_2
    · exact k68_0_3
    · exact k68_0_4
    · exact k68_0_5
    · exact k68_0_6
    · exact k68_0_7
    · exact k68_0_8
    · exact k68_0_9
    · exact k68_0_10
    · exact k68_0_11
    · exact k68_0_12
    · exact k68_0_13
    · exact k68_0_14
    · exact k68_0_15
    · exact k68_0_16
    · exact k68_0_17
    · exact k68_0_18
    · exact k68_0_19
    · exact k68_0_20
    · exact k68_0_21
    · exact k68_0_22
    · exact k68_0_23
    · exact k68_0_24
    · exact k68_0_25
    · exact k68_0_26
    · exact k68_0_27
    · exact k68_0_28
    · exact k68_0_29
    · exact k68_0_30
  · refine Asm.hclsAt_of_cover Asm.A (68 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k68_1_0
  · refine Asm.hclsAt_of_cover Asm.A (68 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k68_2_0
  · refine Asm.hclsAt_of_cover Asm.A (68 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k68_3_0
  · refine Asm.hclsAt_of_cover Asm.A (68 : Fin 97) 4 [(0, 42), (42, 49), (91, 39), (130, 44), (174, 42), (216, 39), (255, 53), (308, 38), (346, 43), (389, 43), (432, 40), (472, 40), (512, 42), (554, 41), (595, 45), (640, 41), (681, 40), (721, 41), (762, 40), (802, 43), (845, 50), (895, 38), (933, 48), (981, 42), (1023, 42), (1065, 42), (1107, 41), (1148, 35), (1183, 42), (1225, 35)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k68_4_0
    · exact k68_4_1
    · exact k68_4_2
    · exact k68_4_3
    · exact k68_4_4
    · exact k68_4_5
    · exact k68_4_6
    · exact k68_4_7
    · exact k68_4_8
    · exact k68_4_9
    · exact k68_4_10
    · exact k68_4_11
    · exact k68_4_12
    · exact k68_4_13
    · exact k68_4_14
    · exact k68_4_15
    · exact k68_4_16
    · exact k68_4_17
    · exact k68_4_18
    · exact k68_4_19
    · exact k68_4_20
    · exact k68_4_21
    · exact k68_4_22
    · exact k68_4_23
    · exact k68_4_24
    · exact k68_4_25
    · exact k68_4_26
    · exact k68_4_27
    · exact k68_4_28
    · exact k68_4_29
  · refine Asm.hclsAt_of_cover Asm.A (68 : Fin 97) 5 [(0, 4)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k68_5_0

end CFSG.LeanEval.Ore.Fi23S
