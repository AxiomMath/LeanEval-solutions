module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C15b_lv3 : (C15b_cfg.Ts 3 C15b_cfg.E.idC).all (okT C15b_cfg (C15b_A 3) 3) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
