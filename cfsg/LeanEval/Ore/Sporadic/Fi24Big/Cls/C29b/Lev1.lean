module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L1all

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C29b_lev_1 : okForced C29b_cfg (C29b_A 1) 1 (C29b_cfg.Ts 1 C29b_cfg.E.idC) = true := C29b_lv1

end CFSG.LeanEval.Ore.Fi24S
