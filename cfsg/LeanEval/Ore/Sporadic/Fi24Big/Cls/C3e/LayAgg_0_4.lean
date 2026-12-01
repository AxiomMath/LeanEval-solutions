module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_4_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_4_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_4_2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_4_3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_4_4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_4_5
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_4_6
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_4_7
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Data2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.CumData

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

@[expose] def C3e_Ls_0_4 : List (ℕ × ℕ) := [C3e_L_0_4_0, C3e_L_0_4_1, C3e_L_0_4_2, C3e_L_0_4_3, C3e_L_0_4_4, C3e_L_0_4_5, C3e_L_0_4_6, C3e_L_0_4_7].flatten

theorem C3e_layer_0_4 : layerGo 306936 (C3e_Ys 0).length
    (fun j v => (Fi24Tables.pathR fi24_checks).ev ((C3e_Ys 0).getD j []) v) (C3e_Cum 0 4)
    C3e_Ls_0_4 = true := by
  unfold C3e_Ls_0_4
  rw [layerGo_flatten]
  simp only [List.all_cons, List.all_nil, Bool.and_true, C3e_Lok_0_4_0, C3e_Lok_0_4_1, C3e_Lok_0_4_2, C3e_Lok_0_4_3, C3e_Lok_0_4_4, C3e_Lok_0_4_5, C3e_Lok_0_4_6, C3e_Lok_0_4_7]

theorem C3e_cum_0_5 : C3e_Cum 0 5 = C3e_Cum 0 4 ||| bitsOf (C3e_Ls_0_4.map Prod.fst) := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S
