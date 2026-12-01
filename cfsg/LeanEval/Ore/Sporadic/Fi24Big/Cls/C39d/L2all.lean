module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C39d_lv2 : (C39d_cfg.Ts 2 C39d_cfg.E.idC).all (okT C39d_cfg (C39d_A 2) 2) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
