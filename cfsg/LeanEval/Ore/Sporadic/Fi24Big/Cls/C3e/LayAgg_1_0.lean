module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_0_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_0_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_0_2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_1_0_3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Data2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.CumData

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

@[expose] def C3e_Ls_1_0 : List (ℕ × ℕ) := [C3e_L_1_0_0, C3e_L_1_0_1, C3e_L_1_0_2, C3e_L_1_0_3].flatten

theorem C3e_layer_1_0 : layerGo 306936 (C3e_Ys 1).length
    (fun j v => (Fi24Tables.pathR fi24_checks).ev ((C3e_Ys 1).getD j []) v) (C3e_Cum 1 0)
    C3e_Ls_1_0 = true := by
  unfold C3e_Ls_1_0
  rw [layerGo_flatten]
  simp only [List.all_cons, List.all_nil, Bool.and_true, C3e_Lok_1_0_0, C3e_Lok_1_0_1, C3e_Lok_1_0_2, C3e_Lok_1_0_3]

theorem C3e_cum_1_1 : C3e_Cum 1 1 = C3e_Cum 1 0 ||| bitsOf (C3e_Ls_1_0.map Prod.fst) := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S
