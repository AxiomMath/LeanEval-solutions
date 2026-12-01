module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_1_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_1_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_1_2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_1_3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_1_4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_1_5
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_1_6
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_1_7
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Data2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.CumData

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

@[expose] def C3e_Ls_1_1 : List (ℕ × ℕ) := [C3e_L_1_1_0, C3e_L_1_1_1, C3e_L_1_1_2, C3e_L_1_1_3, C3e_L_1_1_4, C3e_L_1_1_5, C3e_L_1_1_6, C3e_L_1_1_7].flatten

theorem C3e_layer_1_1 : layerGo 306936 (C3e_Ys 1).length
    (fun j v => (Fi24Tables.pathR fi24_checks).ev ((C3e_Ys 1).getD j []) v) (C3e_Cum 1 1)
    C3e_Ls_1_1 = true := by
  unfold C3e_Ls_1_1
  rw [layerGo_flatten]
  simp only [List.all_cons, List.all_nil, Bool.and_true, C3e_Lok_1_1_0, C3e_Lok_1_1_1, C3e_Lok_1_1_2, C3e_Lok_1_1_3, C3e_Lok_1_1_4, C3e_Lok_1_1_5, C3e_Lok_1_1_6, C3e_Lok_1_1_7]

theorem C3e_cum_1_2 : C3e_Cum 1 2 = C3e_Cum 1 1 ||| bitsOf (C3e_Ls_1_1.map Prod.fst) := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S
