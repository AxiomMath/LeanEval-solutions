module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P103_104_scan_c263 : (((P103_104_cfg.Ts 0 P103_104_cfg.E.idC).drop 157800).take 600).all (okP P103_104_cfg) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
