module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_5_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_5_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_5_2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_5_3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_5_4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_5_5
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_5_6
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_5_7
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_5_8
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_5_9
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_5_10
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_5_11
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_5_12
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_5_13
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_5_14
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_5_15
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_5_16
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_5_17
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_5_18
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Data2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.CumData

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

@[expose] def C3e_Ls_0_5 : List (ℕ × ℕ) := [C3e_L_0_5_0, C3e_L_0_5_1, C3e_L_0_5_2, C3e_L_0_5_3, C3e_L_0_5_4, C3e_L_0_5_5, C3e_L_0_5_6, C3e_L_0_5_7, C3e_L_0_5_8, C3e_L_0_5_9, C3e_L_0_5_10, C3e_L_0_5_11, C3e_L_0_5_12, C3e_L_0_5_13, C3e_L_0_5_14, C3e_L_0_5_15, C3e_L_0_5_16, C3e_L_0_5_17, C3e_L_0_5_18].flatten

theorem C3e_layer_0_5 : layerGo 306936 (C3e_Ys 0).length
    (fun j v => (Fi24Tables.pathR fi24_checks).ev ((C3e_Ys 0).getD j []) v) (C3e_Cum 0 5)
    C3e_Ls_0_5 = true := by
  unfold C3e_Ls_0_5
  rw [layerGo_flatten]
  simp only [List.all_cons, List.all_nil, Bool.and_true, C3e_Lok_0_5_0, C3e_Lok_0_5_1, C3e_Lok_0_5_2, C3e_Lok_0_5_3, C3e_Lok_0_5_4, C3e_Lok_0_5_5, C3e_Lok_0_5_6, C3e_Lok_0_5_7, C3e_Lok_0_5_8, C3e_Lok_0_5_9, C3e_Lok_0_5_10, C3e_Lok_0_5_11, C3e_Lok_0_5_12, C3e_Lok_0_5_13, C3e_Lok_0_5_14, C3e_Lok_0_5_15, C3e_Lok_0_5_16, C3e_Lok_0_5_17, C3e_Lok_0_5_18]

theorem C3e_cum_0_6 : C3e_Cum 0 6 = C3e_Cum 0 5 ||| bitsOf (C3e_Ls_0_5.map Prod.fst) := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S
