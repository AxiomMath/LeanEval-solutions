module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39c.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C39c_lv0_c446 : (((C39c_cfg.Ts 0 C39c_cfg.E.idC).drop 138706).take 311).all (okT C39c_cfg (C39c_A 0) 0) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
