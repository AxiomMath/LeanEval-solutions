module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P105_106.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P105_106_scan_c240 : (((P105_106_cfg.Ts 0 P105_106_cfg.E.idC).drop 144000).take 600).all (okP P105_106_cfg) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
