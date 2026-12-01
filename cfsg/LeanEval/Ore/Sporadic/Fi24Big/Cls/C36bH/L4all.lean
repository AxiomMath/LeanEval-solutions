module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C36bH_lv4 : (C36bH_cfg.Ts 4 C36bH_cfg.E.idC).all (okT C36bH_cfg (C36bH_A 4) 4) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
