module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C6k_lv0_c1082 : (((C6k_cfg.Ts 0 C6k_cfg.E.idC).drop 244532).take 226).all (okT C6k_cfg (C6k_A 0) 0) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
