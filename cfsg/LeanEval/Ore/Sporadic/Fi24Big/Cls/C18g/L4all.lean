module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18g.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C18g_lv4 : (C18g_cfg.Ts 4 C18g_cfg.E.idC).all (okT C18g_cfg (C18g_A 4) 4) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
