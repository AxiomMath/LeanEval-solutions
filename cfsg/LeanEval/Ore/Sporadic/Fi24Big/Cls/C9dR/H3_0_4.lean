module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h3_0_c4 : (((C9dR_cfg.Ts 4 (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 3 3793))).drop 125).take 34).all ((fun t => C9dR_cfg.subT 1 4 (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 3 3793)) t == 0)) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S
