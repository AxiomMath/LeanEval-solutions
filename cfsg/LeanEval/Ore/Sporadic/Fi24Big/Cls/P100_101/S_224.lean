module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P100_101_scan_c224 : (((P100_101_cfg.Ts 0 P100_101_cfg.E.idC).drop 224000).take 1000).all (okP P100_101_cfg) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
