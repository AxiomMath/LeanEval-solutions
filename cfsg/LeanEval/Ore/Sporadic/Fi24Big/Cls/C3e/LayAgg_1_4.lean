module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_5
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_6
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_7
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_8
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_9
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_10
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_11
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_12
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_13
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_14
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_15
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_16
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_17
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_18
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_19
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_20
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_21
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_22
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_23
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_24
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_25
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_26
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_27
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_28
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_29
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_30
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_31
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_32
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_33
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_34
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_35
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_36
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_37
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_38
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_39
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_40
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_4_41
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Data2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.CumData

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

@[expose] def C3e_Ls_1_4 : List (ℕ × ℕ) := [C3e_L_1_4_0, C3e_L_1_4_1, C3e_L_1_4_2, C3e_L_1_4_3, C3e_L_1_4_4, C3e_L_1_4_5, C3e_L_1_4_6, C3e_L_1_4_7, C3e_L_1_4_8, C3e_L_1_4_9, C3e_L_1_4_10, C3e_L_1_4_11, C3e_L_1_4_12, C3e_L_1_4_13, C3e_L_1_4_14, C3e_L_1_4_15, C3e_L_1_4_16, C3e_L_1_4_17, C3e_L_1_4_18, C3e_L_1_4_19, C3e_L_1_4_20, C3e_L_1_4_21, C3e_L_1_4_22, C3e_L_1_4_23, C3e_L_1_4_24, C3e_L_1_4_25, C3e_L_1_4_26, C3e_L_1_4_27, C3e_L_1_4_28, C3e_L_1_4_29, C3e_L_1_4_30, C3e_L_1_4_31, C3e_L_1_4_32, C3e_L_1_4_33, C3e_L_1_4_34, C3e_L_1_4_35, C3e_L_1_4_36, C3e_L_1_4_37, C3e_L_1_4_38, C3e_L_1_4_39, C3e_L_1_4_40, C3e_L_1_4_41].flatten

theorem C3e_layer_1_4 : layerGo 306936 (C3e_Ys 1).length
    (fun j v => (Fi24Tables.pathR fi24_checks).ev ((C3e_Ys 1).getD j []) v) (C3e_Cum 1 4)
    C3e_Ls_1_4 = true := by
  unfold C3e_Ls_1_4
  rw [layerGo_flatten]
  simp only [List.all_cons, List.all_nil, Bool.and_true, C3e_Lok_1_4_0, C3e_Lok_1_4_1, C3e_Lok_1_4_2, C3e_Lok_1_4_3, C3e_Lok_1_4_4, C3e_Lok_1_4_5, C3e_Lok_1_4_6, C3e_Lok_1_4_7, C3e_Lok_1_4_8, C3e_Lok_1_4_9, C3e_Lok_1_4_10, C3e_Lok_1_4_11, C3e_Lok_1_4_12, C3e_Lok_1_4_13, C3e_Lok_1_4_14, C3e_Lok_1_4_15, C3e_Lok_1_4_16, C3e_Lok_1_4_17, C3e_Lok_1_4_18, C3e_Lok_1_4_19, C3e_Lok_1_4_20, C3e_Lok_1_4_21, C3e_Lok_1_4_22, C3e_Lok_1_4_23, C3e_Lok_1_4_24, C3e_Lok_1_4_25, C3e_Lok_1_4_26, C3e_Lok_1_4_27, C3e_Lok_1_4_28, C3e_Lok_1_4_29, C3e_Lok_1_4_30, C3e_Lok_1_4_31, C3e_Lok_1_4_32, C3e_Lok_1_4_33, C3e_Lok_1_4_34, C3e_Lok_1_4_35, C3e_Lok_1_4_36, C3e_Lok_1_4_37, C3e_Lok_1_4_38, C3e_Lok_1_4_39, C3e_Lok_1_4_40, C3e_Lok_1_4_41]

theorem C3e_cum_1_5 : C3e_Cum 1 5 = C3e_Cum 1 4 ||| bitsOf (C3e_Ls_1_4.map Prod.fst) := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S
