module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P45_46_scan_c180 : (((P45_46_cfg.Ts 0 P45_46_cfg.E.idC).drop 180000).take 1000).all (okP P45_46_cfg) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
