module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.L4all

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C27c_lev_4 : okForced C27c_cfg (C27c_A 4) 4 (C27c_cfg.Ts 4 C27c_cfg.E.idC) = true := C27c_lv4

end CFSG.LeanEval.Ore.Fi24S
