module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24f.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24f_lv3 : (C24f_cfg.Ts 3 C24f_cfg.E.idC).all (okT C24f_cfg (C24f_A 3) 3) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
