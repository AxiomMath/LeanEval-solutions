module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.Fi23.KCover
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_1
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_2
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_3
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_4
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_5
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_6
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_7
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_8
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_9
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_10
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_11
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_12
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_13
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_14
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_15
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_16
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_17
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_18
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_19
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_20
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_21
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_22
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_23
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_24
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_25
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_26
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_27
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_28
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_29
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_30
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_31
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_32
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_33
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_34
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_35
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_36
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_37
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_38
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_39
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_40
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_41
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_42
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_43
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_44
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_45
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_46
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_0_47
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_1_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_2_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_3_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_4_0
public import LeanEval.Ore.Sporadic.Fi23.K3.K79_5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem hcls_79 : ∀ i < 6, Asm.HclsAt Asm.A (79 : Fin 97) i := by
  intro i hi
  interval_cases i
  · refine Asm.hclsAt_of_cover Asm.A (79 : Fin 97) 0 [(0, 1078), (1078, 951), (2029, 292), (2321, 378), (2699, 954), (3653, 457), (4110, 648), (4758, 683), (5441, 425), (5866, 533), (6399, 835), (7234, 395), (7629, 600), (8229, 459), (8688, 867), (9555, 801), (10356, 480), (10836, 1038), (11874, 463), (12337, 907), (13244, 416), (13660, 700), (14360, 1107), (15467, 613), (16080, 382), (16462, 349), (16811, 615), (17426, 999), (18425, 1249), (19674, 823), (20497, 461), (20958, 954), (21912, 673), (22585, 1231), (23816, 434), (24250, 662), (24912, 408), (25320, 199), (25519, 448), (25967, 844), (26811, 759), (27570, 351), (27921, 779), (28700, 483), (29183, 658), (29841, 869), (30710, 439), (31149, 522)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k79_0_0
    · exact k79_0_1
    · exact k79_0_2
    · exact k79_0_3
    · exact k79_0_4
    · exact k79_0_5
    · exact k79_0_6
    · exact k79_0_7
    · exact k79_0_8
    · exact k79_0_9
    · exact k79_0_10
    · exact k79_0_11
    · exact k79_0_12
    · exact k79_0_13
    · exact k79_0_14
    · exact k79_0_15
    · exact k79_0_16
    · exact k79_0_17
    · exact k79_0_18
    · exact k79_0_19
    · exact k79_0_20
    · exact k79_0_21
    · exact k79_0_22
    · exact k79_0_23
    · exact k79_0_24
    · exact k79_0_25
    · exact k79_0_26
    · exact k79_0_27
    · exact k79_0_28
    · exact k79_0_29
    · exact k79_0_30
    · exact k79_0_31
    · exact k79_0_32
    · exact k79_0_33
    · exact k79_0_34
    · exact k79_0_35
    · exact k79_0_36
    · exact k79_0_37
    · exact k79_0_38
    · exact k79_0_39
    · exact k79_0_40
    · exact k79_0_41
    · exact k79_0_42
    · exact k79_0_43
    · exact k79_0_44
    · exact k79_0_45
    · exact k79_0_46
    · exact k79_0_47
  · refine Asm.hclsAt_of_cover Asm.A (79 : Fin 97) 1 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k79_1_0
  · refine Asm.hclsAt_of_cover Asm.A (79 : Fin 97) 2 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k79_2_0
  · refine Asm.hclsAt_of_cover Asm.A (79 : Fin 97) 3 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k79_3_0
  · refine Asm.hclsAt_of_cover Asm.A (79 : Fin 97) 4 [(0, 1)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k79_4_0
  · refine Asm.hclsAt_of_cover Asm.A (79 : Fin 97) 5 [(0, 4)] (by decide +kernel) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact k79_5_0

end CFSG.LeanEval.Ore.Fi23S
