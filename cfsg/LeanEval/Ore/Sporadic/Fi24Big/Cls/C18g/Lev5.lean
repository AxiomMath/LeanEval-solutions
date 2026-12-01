module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.L5all

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C18g_lev_5 : okForced C18g_cfg (C18g_A 5) 5 (C18g_cfg.Ts 5 C18g_cfg.E.idC) = true := C18g_lv5

end CFSG.LeanEval.Ore.Fi24S
