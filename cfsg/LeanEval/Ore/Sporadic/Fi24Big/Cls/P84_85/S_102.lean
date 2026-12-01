module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P84_85_scan_c102 : (((P84_85_cfg.Ts 0 P84_85_cfg.E.idC).drop 102000).take 1000).all (okP P84_85_cfg) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
