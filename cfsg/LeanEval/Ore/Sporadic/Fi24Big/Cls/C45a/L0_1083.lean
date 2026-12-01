module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C45a_lv0_c1083 : (((C45a_cfg.Ts 0 C45a_cfg.E.idC).drop 299991).take 277).all (okT C45a_cfg (C45a_A 0) 0) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
