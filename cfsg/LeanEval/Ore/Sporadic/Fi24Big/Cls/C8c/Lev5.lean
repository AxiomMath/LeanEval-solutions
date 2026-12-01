module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.L5all

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C8c_lev_5 : okForced C8c_cfg (C8c_A 5) 5 (C8c_cfg.Ts 5 C8c_cfg.E.idC) = true := C8c_lv5

end CFSG.LeanEval.Ore.Fi24S
