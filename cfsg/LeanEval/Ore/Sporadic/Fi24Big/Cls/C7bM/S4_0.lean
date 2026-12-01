module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C7bM.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C7bM_s4_0 : ((((C7bM_cfg).Ts 4 (C7bM_cfg).E.idC).drop 0).take 243).all (clsM C7bM_cfg (C7bM_Am 4) (C7bM_MV 4) 4) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S
