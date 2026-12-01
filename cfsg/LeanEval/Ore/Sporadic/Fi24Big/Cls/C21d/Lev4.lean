module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21d.L4all

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C21d_lev_4 : okForced C21d_cfg (C21d_A 4) 4 (C21d_cfg.Ts 4 C21d_cfg.E.idC) = true := C21d_lv4

end CFSG.LeanEval.Ore.Fi24S
