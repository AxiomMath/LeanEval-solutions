module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L4all

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C15b_lev_4 : okForced C15b_cfg (C15b_A 4) 4 (C15b_cfg.Ts 4 C15b_cfg.E.idC) = true := C15b_lv4

end CFSG.LeanEval.Ore.Fi24S
