module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C29a_lv0_c1240 : (((C29a_cfg.Ts 0 C29a_cfg.E.idC).drop 205840).take 166).all (okT C29a_cfg (C29a_A 0) 0) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
