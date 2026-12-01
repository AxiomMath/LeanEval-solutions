module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_8_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_8_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_8_2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Lay_0_8_3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Data2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.CumData

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

@[expose] def C3e_Ls_0_8 : List (ℕ × ℕ) := [C3e_L_0_8_0, C3e_L_0_8_1, C3e_L_0_8_2, C3e_L_0_8_3].flatten

theorem C3e_layer_0_8 : layerGo 306936 (C3e_Ys 0).length
    (fun j v => (Fi24Tables.pathR fi24_checks).ev ((C3e_Ys 0).getD j []) v) (C3e_Cum 0 8)
    C3e_Ls_0_8 = true := by
  unfold C3e_Ls_0_8
  rw [layerGo_flatten]
  simp only [List.all_cons, List.all_nil, Bool.and_true, C3e_Lok_0_8_0, C3e_Lok_0_8_1, C3e_Lok_0_8_2, C3e_Lok_0_8_3]

theorem C3e_cum_0_9 : C3e_Cum 0 9 = C3e_Cum 0 8 ||| bitsOf (C3e_Ls_0_8.map Prod.fst) := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S
