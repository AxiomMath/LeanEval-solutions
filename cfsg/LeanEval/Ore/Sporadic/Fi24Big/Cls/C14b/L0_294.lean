module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C14b.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C14b_lv0_c294 : (((C14b_cfg.Ts 0 C14b_cfg.E.idC).drop 287238).take 977).all (okT C14b_cfg (C14b_A 0) 0) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
