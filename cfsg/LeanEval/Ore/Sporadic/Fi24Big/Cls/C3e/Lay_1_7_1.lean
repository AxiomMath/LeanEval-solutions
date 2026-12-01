module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Data2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.CumData

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

@[expose] def C3e_L_1_7_1 : List (ℕ × ℕ) := [(304773, 0), (304833, 0), (304863, 0), (305115, 0), (305844, 0), (306155, 0), (306332, 0), (306491, 0), (306560, 0), (306575, 0)]

theorem C3e_Lok_1_7_1 : layerGo 306936 (C3e_Ys 1).length
    (fun j v => (Fi24Tables.pathR fi24_checks).ev ((C3e_Ys 1).getD j []) v) (C3e_Cum 1 7)
    C3e_L_1_7_1 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S
