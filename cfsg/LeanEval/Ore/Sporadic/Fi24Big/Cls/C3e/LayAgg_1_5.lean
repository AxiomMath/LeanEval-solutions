module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_5
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_6
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_7
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_8
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_9
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_10
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_11
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_12
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_13
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_14
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_15
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_16
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_17
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_18
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_19
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_20
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_21
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_22
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_23
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_24
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_25
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_26
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_27
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_28
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_29
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_30
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_31
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_32
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_33
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_34
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_5_35
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Data2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.CumData

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

@[expose] def C3e_Ls_1_5 : List (ℕ × ℕ) := [C3e_L_1_5_0, C3e_L_1_5_1, C3e_L_1_5_2, C3e_L_1_5_3, C3e_L_1_5_4, C3e_L_1_5_5, C3e_L_1_5_6, C3e_L_1_5_7, C3e_L_1_5_8, C3e_L_1_5_9, C3e_L_1_5_10, C3e_L_1_5_11, C3e_L_1_5_12, C3e_L_1_5_13, C3e_L_1_5_14, C3e_L_1_5_15, C3e_L_1_5_16, C3e_L_1_5_17, C3e_L_1_5_18, C3e_L_1_5_19, C3e_L_1_5_20, C3e_L_1_5_21, C3e_L_1_5_22, C3e_L_1_5_23, C3e_L_1_5_24, C3e_L_1_5_25, C3e_L_1_5_26, C3e_L_1_5_27, C3e_L_1_5_28, C3e_L_1_5_29, C3e_L_1_5_30, C3e_L_1_5_31, C3e_L_1_5_32, C3e_L_1_5_33, C3e_L_1_5_34, C3e_L_1_5_35].flatten

theorem C3e_layer_1_5 : layerGo 306936 (C3e_Ys 1).length
    (fun j v => (Fi24Tables.pathR fi24_checks).ev ((C3e_Ys 1).getD j []) v) (C3e_Cum 1 5)
    C3e_Ls_1_5 = true := by
  unfold C3e_Ls_1_5
  rw [layerGo_flatten]
  simp only [List.all_cons, List.all_nil, Bool.and_true, C3e_Lok_1_5_0, C3e_Lok_1_5_1, C3e_Lok_1_5_2, C3e_Lok_1_5_3, C3e_Lok_1_5_4, C3e_Lok_1_5_5, C3e_Lok_1_5_6, C3e_Lok_1_5_7, C3e_Lok_1_5_8, C3e_Lok_1_5_9, C3e_Lok_1_5_10, C3e_Lok_1_5_11, C3e_Lok_1_5_12, C3e_Lok_1_5_13, C3e_Lok_1_5_14, C3e_Lok_1_5_15, C3e_Lok_1_5_16, C3e_Lok_1_5_17, C3e_Lok_1_5_18, C3e_Lok_1_5_19, C3e_Lok_1_5_20, C3e_Lok_1_5_21, C3e_Lok_1_5_22, C3e_Lok_1_5_23, C3e_Lok_1_5_24, C3e_Lok_1_5_25, C3e_Lok_1_5_26, C3e_Lok_1_5_27, C3e_Lok_1_5_28, C3e_Lok_1_5_29, C3e_Lok_1_5_30, C3e_Lok_1_5_31, C3e_Lok_1_5_32, C3e_Lok_1_5_33, C3e_Lok_1_5_34, C3e_Lok_1_5_35]

theorem C3e_cum_1_6 : C3e_Cum 1 6 = C3e_Cum 1 5 ||| bitsOf (C3e_Ls_1_5.map Prod.fst) := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S
