module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24f.L1all

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24f_lev_1 : okForced C24f_cfg (C24f_A 1) 1 (C24f_cfg.Ts 1 C24f_cfg.E.idC) = true := C24f_lv1

end CFSG.LeanEval.Ore.Fi24S
