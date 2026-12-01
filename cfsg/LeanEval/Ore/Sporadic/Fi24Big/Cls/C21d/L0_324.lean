module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21d.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C21d_lv0_c324 : (((C21d_cfg.Ts 0 C21d_cfg.E.idC).drop 161676).take 499).all (okT C21d_cfg (C21d_A 0) 0) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
