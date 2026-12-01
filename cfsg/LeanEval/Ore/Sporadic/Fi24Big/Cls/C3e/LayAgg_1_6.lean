module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_6_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_6_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_6_2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_6_3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_6_4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_6_5
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_6_6
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_6_7
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_6_8
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Data2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.CumData

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

@[expose] def C3e_Ls_1_6 : List (ℕ × ℕ) := [C3e_L_1_6_0, C3e_L_1_6_1, C3e_L_1_6_2, C3e_L_1_6_3, C3e_L_1_6_4, C3e_L_1_6_5, C3e_L_1_6_6, C3e_L_1_6_7, C3e_L_1_6_8].flatten

theorem C3e_layer_1_6 : layerGo 306936 (C3e_Ys 1).length
    (fun j v => (Fi24Tables.pathR fi24_checks).ev ((C3e_Ys 1).getD j []) v) (C3e_Cum 1 6)
    C3e_Ls_1_6 = true := by
  unfold C3e_Ls_1_6
  rw [layerGo_flatten]
  simp only [List.all_cons, List.all_nil, Bool.and_true, C3e_Lok_1_6_0, C3e_Lok_1_6_1, C3e_Lok_1_6_2, C3e_Lok_1_6_3, C3e_Lok_1_6_4, C3e_Lok_1_6_5, C3e_Lok_1_6_6, C3e_Lok_1_6_7, C3e_Lok_1_6_8]

theorem C3e_cum_1_7 : C3e_Cum 1 7 = C3e_Cum 1 6 ||| bitsOf (C3e_Ls_1_6.map Prod.fst) := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S
