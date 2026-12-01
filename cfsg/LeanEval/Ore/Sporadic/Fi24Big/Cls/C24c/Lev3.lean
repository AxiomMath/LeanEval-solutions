module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24c.L3all

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24c_lev_3 : okForced C24c_cfg (C24c_A 3) 3 (C24c_cfg.Ts 3 C24c_cfg.E.idC) = true := C24c_lv3

end CFSG.LeanEval.Ore.Fi24S
