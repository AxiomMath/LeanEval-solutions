module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C14b.L2all

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C14b_lev_2 : okForced C14b_cfg (C14b_A 2) 2 (C14b_cfg.Ts 2 C14b_cfg.E.idC) = true := C14b_lv2

end CFSG.LeanEval.Ore.Fi24S
