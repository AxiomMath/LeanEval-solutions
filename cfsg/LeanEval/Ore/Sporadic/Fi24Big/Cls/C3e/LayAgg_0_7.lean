module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_7_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_7_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_7_2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_7_3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_7_4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_7_5
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_7_6
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_7_7
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_7_8
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_7_9
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_7_10
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_7_11
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_7_12
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_7_13
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_7_14
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_7_15
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_7_16
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_7_17
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_7_18
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_7_19
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_7_20
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_7_21
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_7_22
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_7_23
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_7_24
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_7_25
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_7_26
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_7_27
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_7_28
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Data2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.CumData

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

@[expose] def C3e_Ls_0_7 : List (ℕ × ℕ) := [C3e_L_0_7_0, C3e_L_0_7_1, C3e_L_0_7_2, C3e_L_0_7_3, C3e_L_0_7_4, C3e_L_0_7_5, C3e_L_0_7_6, C3e_L_0_7_7, C3e_L_0_7_8, C3e_L_0_7_9, C3e_L_0_7_10, C3e_L_0_7_11, C3e_L_0_7_12, C3e_L_0_7_13, C3e_L_0_7_14, C3e_L_0_7_15, C3e_L_0_7_16, C3e_L_0_7_17, C3e_L_0_7_18, C3e_L_0_7_19, C3e_L_0_7_20, C3e_L_0_7_21, C3e_L_0_7_22, C3e_L_0_7_23, C3e_L_0_7_24, C3e_L_0_7_25, C3e_L_0_7_26, C3e_L_0_7_27, C3e_L_0_7_28].flatten

theorem C3e_layer_0_7 : layerGo 306936 (C3e_Ys 0).length
    (fun j v => (Fi24Tables.pathR fi24_checks).ev ((C3e_Ys 0).getD j []) v) (C3e_Cum 0 7)
    C3e_Ls_0_7 = true := by
  unfold C3e_Ls_0_7
  rw [layerGo_flatten]
  simp only [List.all_cons, List.all_nil, Bool.and_true, C3e_Lok_0_7_0, C3e_Lok_0_7_1, C3e_Lok_0_7_2, C3e_Lok_0_7_3, C3e_Lok_0_7_4, C3e_Lok_0_7_5, C3e_Lok_0_7_6, C3e_Lok_0_7_7, C3e_Lok_0_7_8, C3e_Lok_0_7_9, C3e_Lok_0_7_10, C3e_Lok_0_7_11, C3e_Lok_0_7_12, C3e_Lok_0_7_13, C3e_Lok_0_7_14, C3e_Lok_0_7_15, C3e_Lok_0_7_16, C3e_Lok_0_7_17, C3e_Lok_0_7_18, C3e_Lok_0_7_19, C3e_Lok_0_7_20, C3e_Lok_0_7_21, C3e_Lok_0_7_22, C3e_Lok_0_7_23, C3e_Lok_0_7_24, C3e_Lok_0_7_25, C3e_Lok_0_7_26, C3e_Lok_0_7_27, C3e_Lok_0_7_28]

theorem C3e_cum_0_8 : C3e_Cum 0 8 = C3e_Cum 0 7 ||| bitsOf (C3e_Ls_0_7.map Prod.fst) := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S
