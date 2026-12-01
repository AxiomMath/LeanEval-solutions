module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P70_71.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P70_71_scan_c430 : (((P70_71_cfg.Ts 0 P70_71_cfg.E.idC).drop 258000).take 600).all (okP P70_71_cfg) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
