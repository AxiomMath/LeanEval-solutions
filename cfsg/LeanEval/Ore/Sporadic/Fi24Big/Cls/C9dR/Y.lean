module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_hY_bool : ((List.range 6).all fun i => (C9dR_Ys i).all fun y => chkY C9dR_cs y i) = true := by
  decide +kernel

theorem C9dR_hFo_bool : ((List.range 6).all fun i => forestGo 306936 (C9dR_Ys i).length
    (fun j v => (Fi24Tables.pathR fi24_checks).ev ((C9dR_Ys i).getD j []) v) (C9dR_R i) (C9dR_Fo i)) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S
