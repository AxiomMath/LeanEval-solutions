module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45a.L4all

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C45a_lev_4 : okForced C45a_cfg (C45a_A 4) 4 (C45a_cfg.Ts 4 C45a_cfg.E.idC) = true := C45a_lv4

end CFSG.LeanEval.Ore.Fi24S
