module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C45b_lv1 : (C45b_cfg.Ts 1 C45b_cfg.E.idC).all (okT C45b_cfg (C45b_A 1) 1) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
