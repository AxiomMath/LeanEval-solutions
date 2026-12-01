module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C39d.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C39d_lv0_c708 : (((C39d_cfg.Ts 0 C39d_cfg.E.idC).drop 264792).take 374).all (okT C39d_cfg (C39d_A 0) 0) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
