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

@[expose] def C3e_L_0_9_0 : List (ℕ × ℕ) := [(63105, 0), (239908, 0), (255627, 0), (263213, 0), (272668, 0), (285896, 0)]

theorem C3e_Lok_0_9_0 : layerGo 306936 (C3e_Ys 0).length
    (fun j v => (Fi24Tables.pathR fi24_checks).ev ((C3e_Ys 0).getD j []) v) (C3e_Cum 0 9)
    C3e_L_0_9_0 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S
