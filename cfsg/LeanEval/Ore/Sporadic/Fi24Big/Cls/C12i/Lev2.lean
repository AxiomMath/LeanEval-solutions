module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12i.L2all

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C12i_lev_2 : okForced C12i_cfg (C12i_A 2) 2 (C12i_cfg.Ts 2 C12i_cfg.E.idC) = true := C12i_lv2

end CFSG.LeanEval.Ore.Fi24S
