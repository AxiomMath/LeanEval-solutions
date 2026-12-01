module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.L5all

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24d_lev_5 : okForced C24d_cfg (C24d_A 5) 5 (C24d_cfg.Ts 5 C24d_cfg.E.idC) = true := C24d_lv5

end CFSG.LeanEval.Ore.Fi24S
