module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_2_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_2_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_2_2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_2_3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_2_4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_2_5
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_2_6
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_2_7
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_2_8
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_2_9
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_2_10
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_2_11
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_2_12
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_2_13
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_2_14
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_2_15
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_2_16
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_2_17
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_2_18
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Data2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.CumData

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

@[expose] def C3e_Ls_1_2 : List (ℕ × ℕ) := [C3e_L_1_2_0, C3e_L_1_2_1, C3e_L_1_2_2, C3e_L_1_2_3, C3e_L_1_2_4, C3e_L_1_2_5, C3e_L_1_2_6, C3e_L_1_2_7, C3e_L_1_2_8, C3e_L_1_2_9, C3e_L_1_2_10, C3e_L_1_2_11, C3e_L_1_2_12, C3e_L_1_2_13, C3e_L_1_2_14, C3e_L_1_2_15, C3e_L_1_2_16, C3e_L_1_2_17, C3e_L_1_2_18].flatten

theorem C3e_layer_1_2 : layerGo 306936 (C3e_Ys 1).length
    (fun j v => (Fi24Tables.pathR fi24_checks).ev ((C3e_Ys 1).getD j []) v) (C3e_Cum 1 2)
    C3e_Ls_1_2 = true := by
  unfold C3e_Ls_1_2
  rw [layerGo_flatten]
  simp only [List.all_cons, List.all_nil, Bool.and_true, C3e_Lok_1_2_0, C3e_Lok_1_2_1, C3e_Lok_1_2_2, C3e_Lok_1_2_3, C3e_Lok_1_2_4, C3e_Lok_1_2_5, C3e_Lok_1_2_6, C3e_Lok_1_2_7, C3e_Lok_1_2_8, C3e_Lok_1_2_9, C3e_Lok_1_2_10, C3e_Lok_1_2_11, C3e_Lok_1_2_12, C3e_Lok_1_2_13, C3e_Lok_1_2_14, C3e_Lok_1_2_15, C3e_Lok_1_2_16, C3e_Lok_1_2_17, C3e_Lok_1_2_18]

theorem C3e_cum_1_3 : C3e_Cum 1 3 = C3e_Cum 1 2 ||| bitsOf (C3e_Ls_1_2.map Prod.fst) := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S
