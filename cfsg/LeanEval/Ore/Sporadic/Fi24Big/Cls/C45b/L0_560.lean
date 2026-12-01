module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C45b_lv0_c560 : (((C45b_cfg.Ts 0 C45b_cfg.E.idC).drop 220080).take 393).all (okT C45b_cfg (C45b_A 0) 0) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
