module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L2all

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C18h_lev_2 : okForced C18h_cfg (C18h_A 2) 2 (C18h_cfg.Ts 2 C18h_cfg.E.idC) = true := C18h_lv2

end CFSG.LeanEval.Ore.Fi24S
