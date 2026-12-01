module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_c4_c0 : (((C9dR_Rc 4).drop 0).take 26).all (repBool C9dR_cfg 4) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S
