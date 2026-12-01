module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C42c.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C42c_lv1 : (C42c_cfg.Ts 1 C42c_cfg.E.idC).all (okT C42c_cfg (C42c_A 1) 1) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
