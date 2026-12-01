module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L2all

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C6k_lev_2 : okForced C6k_cfg (C6k_A 2) 2 (C6k_cfg.Ts 2 C6k_cfg.E.idC) = true := C6k_lv2

end CFSG.LeanEval.Ore.Fi24S
