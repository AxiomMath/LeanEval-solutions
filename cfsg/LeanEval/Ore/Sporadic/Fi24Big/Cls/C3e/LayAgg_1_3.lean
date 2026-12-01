module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_5
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_6
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_7
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_8
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_9
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_10
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_11
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_12
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_13
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_14
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_15
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_16
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_17
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_18
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_19
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_20
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_21
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_22
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_23
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_24
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_25
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_26
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_27
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_28
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_29
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_30
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_3_31
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Data2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.CumData

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

@[expose] def C3e_Ls_1_3 : List (ℕ × ℕ) := [C3e_L_1_3_0, C3e_L_1_3_1, C3e_L_1_3_2, C3e_L_1_3_3, C3e_L_1_3_4, C3e_L_1_3_5, C3e_L_1_3_6, C3e_L_1_3_7, C3e_L_1_3_8, C3e_L_1_3_9, C3e_L_1_3_10, C3e_L_1_3_11, C3e_L_1_3_12, C3e_L_1_3_13, C3e_L_1_3_14, C3e_L_1_3_15, C3e_L_1_3_16, C3e_L_1_3_17, C3e_L_1_3_18, C3e_L_1_3_19, C3e_L_1_3_20, C3e_L_1_3_21, C3e_L_1_3_22, C3e_L_1_3_23, C3e_L_1_3_24, C3e_L_1_3_25, C3e_L_1_3_26, C3e_L_1_3_27, C3e_L_1_3_28, C3e_L_1_3_29, C3e_L_1_3_30, C3e_L_1_3_31].flatten

theorem C3e_layer_1_3 : layerGo 306936 (C3e_Ys 1).length
    (fun j v => (Fi24Tables.pathR fi24_checks).ev ((C3e_Ys 1).getD j []) v) (C3e_Cum 1 3)
    C3e_Ls_1_3 = true := by
  unfold C3e_Ls_1_3
  rw [layerGo_flatten]
  simp only [List.all_cons, List.all_nil, Bool.and_true, C3e_Lok_1_3_0, C3e_Lok_1_3_1, C3e_Lok_1_3_2, C3e_Lok_1_3_3, C3e_Lok_1_3_4, C3e_Lok_1_3_5, C3e_Lok_1_3_6, C3e_Lok_1_3_7, C3e_Lok_1_3_8, C3e_Lok_1_3_9, C3e_Lok_1_3_10, C3e_Lok_1_3_11, C3e_Lok_1_3_12, C3e_Lok_1_3_13, C3e_Lok_1_3_14, C3e_Lok_1_3_15, C3e_Lok_1_3_16, C3e_Lok_1_3_17, C3e_Lok_1_3_18, C3e_Lok_1_3_19, C3e_Lok_1_3_20, C3e_Lok_1_3_21, C3e_Lok_1_3_22, C3e_Lok_1_3_23, C3e_Lok_1_3_24, C3e_Lok_1_3_25, C3e_Lok_1_3_26, C3e_Lok_1_3_27, C3e_Lok_1_3_28, C3e_Lok_1_3_29, C3e_Lok_1_3_30, C3e_Lok_1_3_31]

theorem C3e_cum_1_4 : C3e_Cum 1 4 = C3e_Cum 1 3 ||| bitsOf (C3e_Ls_1_3.map Prod.fst) := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S
