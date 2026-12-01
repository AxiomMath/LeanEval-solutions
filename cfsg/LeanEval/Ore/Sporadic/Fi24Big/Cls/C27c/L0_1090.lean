module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C27c_lv0_c1090 : (((C27c_cfg.Ts 0 C27c_cfg.E.idC).drop 203830).take 187).all (okT C27c_cfg (C27c_A 0) 0) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
