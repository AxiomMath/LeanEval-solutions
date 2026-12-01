module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C12j_lv3 : (C12j_cfg.Ts 3 C12j_cfg.E.idC).all (okT C12j_cfg (C12j_A 3) 3) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
