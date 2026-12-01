module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0all

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C12j_lev_0 : okForced C12j_cfg (C12j_A 0) 0 (C12j_cfg.Ts 0 C12j_cfg.E.idC) = true := C12j_lv0

end CFSG.LeanEval.Ore.Fi24S
