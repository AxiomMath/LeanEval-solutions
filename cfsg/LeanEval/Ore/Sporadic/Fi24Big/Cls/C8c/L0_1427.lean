module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C8c.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C8c_lv0_c1427 : (((C8c_cfg.Ts 0 C8c_cfg.E.idC).drop 289681).take 203).all (okT C8c_cfg (C8c_A 0) 0) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
