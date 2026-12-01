module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C36bH_lv3_c232 : (((C36bH_cfg.Ts 3 C36bH_cfg.E.idC).drop 80504).take 347).all (okT C36bH_cfg (C36bH_A 3) 3) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
