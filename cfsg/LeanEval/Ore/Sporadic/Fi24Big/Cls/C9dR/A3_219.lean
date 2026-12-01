module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_a3_c219 : (((C9dR_cfg.Ts 3 C9dR_cfg.E.idC).drop 59838).take 280).all (clsTo C9dR_cfg (C9dR_A 3) (C9dR_V 3) 3) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S
