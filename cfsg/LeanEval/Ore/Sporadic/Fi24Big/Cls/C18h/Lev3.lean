module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3all

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C18h_lev_3 : okForced C18h_cfg (C18h_A 3) 3 (C18h_cfg.Ts 3 C18h_cfg.E.idC) = true := C18h_lv3

end CFSG.LeanEval.Ore.Fi24S
