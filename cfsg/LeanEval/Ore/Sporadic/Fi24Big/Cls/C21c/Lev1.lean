module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21c.L1all

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C21c_lev_1 : okForced C21c_cfg (C21c_A 1) 1 (C21c_cfg.Ts 1 C21c_cfg.E.idC) = true := C21c_lv1

end CFSG.LeanEval.Ore.Fi24S
