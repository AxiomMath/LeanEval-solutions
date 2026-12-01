module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.L1all

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C36bH_lev_1 : okForced C36bH_cfg (C36bH_A 1) 1 (C36bH_cfg.Ts 1 C36bH_cfg.E.idC) = true := C36bH_lv1

end CFSG.LeanEval.Ore.Fi24S
