module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29a.L3all

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C29a_lev_3 : okForced C29a_cfg (C29a_A 3) 3 (C29a_cfg.Ts 3 C29a_cfg.E.idC) = true := C29a_lv3

end CFSG.LeanEval.Ore.Fi24S
