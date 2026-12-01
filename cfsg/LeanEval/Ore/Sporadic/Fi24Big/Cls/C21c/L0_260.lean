module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C21c_lv0_c260 : (((C21c_cfg.Ts 0 C21c_cfg.E.idC).drop 150800).take 580).all (okT C21c_cfg (C21c_A 0) 0) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
