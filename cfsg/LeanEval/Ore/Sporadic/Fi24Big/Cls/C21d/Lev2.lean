module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C21d.L2all

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C21d_lev_2 : okForced C21d_cfg (C21d_A 2) 2 (C21d_cfg.Ts 2 C21d_cfg.E.idC) = true := C21d_lv2

end CFSG.LeanEval.Ore.Fi24S
