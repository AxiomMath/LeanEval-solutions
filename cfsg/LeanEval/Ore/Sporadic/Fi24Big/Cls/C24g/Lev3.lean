module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24g.L3all

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24g_lev_3 : okForced C24g_cfg (C24g_A 3) 3 (C24g_cfg.Ts 3 C24g_cfg.E.idC) = true := C24g_lv3

end CFSG.LeanEval.Ore.Fi24S
