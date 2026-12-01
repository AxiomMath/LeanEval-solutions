module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.L0all

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C42c_lev_0 : okForced C42c_cfg (C42c_A 0) 0 (C42c_cfg.Ts 0 C42c_cfg.E.idC) = true := C42c_lv0

end CFSG.LeanEval.Ore.Fi24S
