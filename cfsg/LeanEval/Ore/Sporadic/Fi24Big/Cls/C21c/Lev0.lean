module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L0all

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C21c_lev_0 : okForced C21c_cfg (C21c_A 0) 0 (C21c_cfg.Ts 0 C21c_cfg.E.idC) = true := C21c_lv0

end CFSG.LeanEval.Ore.Fi24S
