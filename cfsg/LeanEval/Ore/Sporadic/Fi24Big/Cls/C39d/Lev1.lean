module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L1all

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C39d_lev_1 : okForced C39d_cfg (C39d_A 1) 1 (C39d_cfg.Ts 1 C39d_cfg.E.idC) = true := C39d_lv1

end CFSG.LeanEval.Ore.Fi24S
