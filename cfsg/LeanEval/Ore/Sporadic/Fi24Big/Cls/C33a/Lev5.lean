module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L5all

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C33a_lev_5 : okForced C33a_cfg (C33a_A 5) 5 (C33a_cfg.Ts 5 C33a_cfg.E.idC) = true := C33a_lv5

end CFSG.LeanEval.Ore.Fi24S
