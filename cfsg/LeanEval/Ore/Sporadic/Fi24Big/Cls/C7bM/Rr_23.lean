module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C7bM_rr23 : (((C7bM_R0).drop 100).take 1).all (repBool C7bM_cfg 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S
