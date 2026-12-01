module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_20
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_21
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_22
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_23
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_24
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_25
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_26
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_27
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_28
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_29
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_30
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_31
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_32
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_33
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_34
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_35
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_36
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_37
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_38
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_39
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_40
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_0_41
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_4_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_4_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_4_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_4_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_4_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_4_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_4_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K28_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_28 : ∀ i < 6, Asm.HclsAt Asm.A (28 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (28 : Fin 97) 0 [(0, 771), (771, 771), (1542, 771), (2313, 771), (3084, 771), (3855, 771), (4626, 771), (5397, 771), (6168, 771), (6939, 771), (7710, 771), (8481, 771), (9252, 771), (10023, 771), (10794, 771), (11565, 771), (12336, 771), (13107, 771), (13878, 771), (14649, 771), (15420, 771), (16191, 771), (16962, 771), (17733, 771), (18504, 771), (19275, 771), (20046, 771), (20817, 771), (21588, 771), (22359, 771), (23130, 771), (23901, 771), (24672, 771), (25443, 771), (26214, 771), (26985, 771), (27756, 771), (28527, 771), (29298, 771), (30069, 771), (30840, 771), (31611, 60)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k28_0_0
    · exact k28_0_1
    · exact k28_0_2
    · exact k28_0_3
    · exact k28_0_4
    · exact k28_0_5
    · exact k28_0_6
    · exact k28_0_7
    · exact k28_0_8
    · exact k28_0_9
    · exact k28_0_10
    · exact k28_0_11
    · exact k28_0_12
    · exact k28_0_13
    · exact k28_0_14
    · exact k28_0_15
    · exact k28_0_16
    · exact k28_0_17
    · exact k28_0_18
    · exact k28_0_19
    · exact k28_0_20
    · exact k28_0_21
    · exact k28_0_22
    · exact k28_0_23
    · exact k28_0_24
    · exact k28_0_25
    · exact k28_0_26
    · exact k28_0_27
    · exact k28_0_28
    · exact k28_0_29
    · exact k28_0_30
    · exact k28_0_31
    · exact k28_0_32
    · exact k28_0_33
    · exact k28_0_34
    · exact k28_0_35
    · exact k28_0_36
    · exact k28_0_37
    · exact k28_0_38
    · exact k28_0_39
    · exact k28_0_40
    · exact k28_0_41
  · refine Asm.hclsAt_of_cover Asm.A (28 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k28_1_0
  · refine Asm.hclsAt_of_cover Asm.A (28 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k28_2_0
  · refine Asm.hclsAt_of_cover Asm.A (28 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k28_3_0
  · refine Asm.hclsAt_of_cover Asm.A (28 : Fin 97) 4 [(0, 196), (196, 158), (354, 165), (519, 118), (637, 178), (815, 177), (992, 163), (1155, 105)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k28_4_0
    · exact k28_4_1
    · exact k28_4_2
    · exact k28_4_3
    · exact k28_4_4
    · exact k28_4_5
    · exact k28_4_6
    · exact k28_4_7
  · refine Asm.hclsAt_of_cover Asm.A (28 : Fin 97) 5 [(0, 4)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k28_5_0

end CFSG.LeanEval.Ore.Fi23S
