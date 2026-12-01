module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.L3all

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C39d_lev_3 : okForced C39d_cfg (C39d_A 3) 3 (C39d_cfg.Ts 3 C39d_cfg.E.idC) = true := C39d_lv3

end CFSG.LeanEval.Ore.Fi24S
