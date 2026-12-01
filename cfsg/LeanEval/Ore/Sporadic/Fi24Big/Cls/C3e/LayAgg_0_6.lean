module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_5
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_6
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_7
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_8
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_9
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_10
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_11
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_12
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_13
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_14
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_15
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_16
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_17
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_18
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_19
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_20
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_21
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_22
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_23
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_24
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_25
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_26
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_27
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_28
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_29
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_30
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_31
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_32
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_33
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_34
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_35
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_36
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_37
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_6_38
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Data2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.CumData

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

@[expose] def C3e_Ls_0_6 : List (ℕ × ℕ) := [C3e_L_0_6_0, C3e_L_0_6_1, C3e_L_0_6_2, C3e_L_0_6_3, C3e_L_0_6_4, C3e_L_0_6_5, C3e_L_0_6_6, C3e_L_0_6_7, C3e_L_0_6_8, C3e_L_0_6_9, C3e_L_0_6_10, C3e_L_0_6_11, C3e_L_0_6_12, C3e_L_0_6_13, C3e_L_0_6_14, C3e_L_0_6_15, C3e_L_0_6_16, C3e_L_0_6_17, C3e_L_0_6_18, C3e_L_0_6_19, C3e_L_0_6_20, C3e_L_0_6_21, C3e_L_0_6_22, C3e_L_0_6_23, C3e_L_0_6_24, C3e_L_0_6_25, C3e_L_0_6_26, C3e_L_0_6_27, C3e_L_0_6_28, C3e_L_0_6_29, C3e_L_0_6_30, C3e_L_0_6_31, C3e_L_0_6_32, C3e_L_0_6_33, C3e_L_0_6_34, C3e_L_0_6_35, C3e_L_0_6_36, C3e_L_0_6_37, C3e_L_0_6_38].flatten

theorem C3e_layer_0_6 : layerGo 306936 (C3e_Ys 0).length
    (fun j v => (Fi24Tables.pathR fi24_checks).ev ((C3e_Ys 0).getD j []) v) (C3e_Cum 0 6)
    C3e_Ls_0_6 = true := by
  unfold C3e_Ls_0_6
  rw [layerGo_flatten]
  simp only [List.all_cons, List.all_nil, Bool.and_true, C3e_Lok_0_6_0, C3e_Lok_0_6_1, C3e_Lok_0_6_2, C3e_Lok_0_6_3, C3e_Lok_0_6_4, C3e_Lok_0_6_5, C3e_Lok_0_6_6, C3e_Lok_0_6_7, C3e_Lok_0_6_8, C3e_Lok_0_6_9, C3e_Lok_0_6_10, C3e_Lok_0_6_11, C3e_Lok_0_6_12, C3e_Lok_0_6_13, C3e_Lok_0_6_14, C3e_Lok_0_6_15, C3e_Lok_0_6_16, C3e_Lok_0_6_17, C3e_Lok_0_6_18, C3e_Lok_0_6_19, C3e_Lok_0_6_20, C3e_Lok_0_6_21, C3e_Lok_0_6_22, C3e_Lok_0_6_23, C3e_Lok_0_6_24, C3e_Lok_0_6_25, C3e_Lok_0_6_26, C3e_Lok_0_6_27, C3e_Lok_0_6_28, C3e_Lok_0_6_29, C3e_Lok_0_6_30, C3e_Lok_0_6_31, C3e_Lok_0_6_32, C3e_Lok_0_6_33, C3e_Lok_0_6_34, C3e_Lok_0_6_35, C3e_Lok_0_6_36, C3e_Lok_0_6_37, C3e_Lok_0_6_38]

theorem C3e_cum_0_7 : C3e_Cum 0 7 = C3e_Cum 0 6 ||| bitsOf (C3e_Ls_0_6.map Prod.fst) := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S
