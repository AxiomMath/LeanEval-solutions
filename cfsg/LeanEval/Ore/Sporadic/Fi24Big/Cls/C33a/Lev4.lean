module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.L4all

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C33a_lev_4 : okForced C33a_cfg (C33a_A 4) 4 (C33a_cfg.Ts 4 C33a_cfg.E.idC) = true := C33a_lv4

end CFSG.LeanEval.Ore.Fi24S
