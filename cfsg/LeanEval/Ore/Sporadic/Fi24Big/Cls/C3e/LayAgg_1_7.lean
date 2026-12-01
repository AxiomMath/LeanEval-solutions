module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_7_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_7_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Data2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.CumData

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

@[expose] def C3e_Ls_1_7 : List (ℕ × ℕ) := [C3e_L_1_7_0, C3e_L_1_7_1].flatten

theorem C3e_layer_1_7 : layerGo 306936 (C3e_Ys 1).length
    (fun j v => (Fi24Tables.pathR fi24_checks).ev ((C3e_Ys 1).getD j []) v) (C3e_Cum 1 7)
    C3e_Ls_1_7 = true := by
  unfold C3e_Ls_1_7
  rw [layerGo_flatten]
  simp only [List.all_cons, List.all_nil, Bool.and_true, C3e_Lok_1_7_0, C3e_Lok_1_7_1]

theorem C3e_cum_1_8 : C3e_Cum 1 8 = C3e_Cum 1 7 ||| bitsOf (C3e_Ls_1_7.map Prod.fst) := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S
