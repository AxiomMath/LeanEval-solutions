module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.L2all

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C39c_lev_2 : okForced C39c_cfg (C39c_A 2) 2 (C39c_cfg.Ts 2 C39c_cfg.E.idC) = true := C39c_lv2

end CFSG.LeanEval.Ore.Fi24S
