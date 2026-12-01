module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_0_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_0_20
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_0_21
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_0_22
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_0_23
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_0_24
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_0_25
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_0_26
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_0_27
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K16_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_16 : ∀ i < 6, Asm.HclsAt Asm.A (16 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (16 : Fin 97) 0 [(0, 1326), (1326, 946), (2272, 964), (3236, 650), (3886, 783), (4669, 1209), (5878, 1249), (7127, 725), (7852, 1095), (8947, 1271), (10218, 1228), (11446, 1944), (13390, 1086), (14476, 1212), (15688, 970), (16658, 919), (17577, 1387), (18964, 1375), (20339, 1045), (21384, 1142), (22526, 1298), (23824, 794), (24618, 806), (25424, 1163), (26587, 1575), (28162, 1552), (29714, 1073), (30787, 884)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k16_0_0
    · exact k16_0_1
    · exact k16_0_2
    · exact k16_0_3
    · exact k16_0_4
    · exact k16_0_5
    · exact k16_0_6
    · exact k16_0_7
    · exact k16_0_8
    · exact k16_0_9
    · exact k16_0_10
    · exact k16_0_11
    · exact k16_0_12
    · exact k16_0_13
    · exact k16_0_14
    · exact k16_0_15
    · exact k16_0_16
    · exact k16_0_17
    · exact k16_0_18
    · exact k16_0_19
    · exact k16_0_20
    · exact k16_0_21
    · exact k16_0_22
    · exact k16_0_23
    · exact k16_0_24
    · exact k16_0_25
    · exact k16_0_26
    · exact k16_0_27
  · refine Asm.hclsAt_of_cover Asm.A (16 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k16_1_0
  · refine Asm.hclsAt_of_cover Asm.A (16 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k16_2_0
  · refine Asm.hclsAt_of_cover Asm.A (16 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k16_3_0
  · refine Asm.hclsAt_of_cover Asm.A (16 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k16_4_0
  · refine Asm.hclsAt_of_cover Asm.A (16 : Fin 97) 5 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k16_5_0

end CFSG.LeanEval.Ore.Fi23S
