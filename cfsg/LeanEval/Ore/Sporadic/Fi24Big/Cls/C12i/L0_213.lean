module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12i.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C12i_lv0_c213 : (((C12i_cfg.Ts 0 C12i_cfg.E.idC).drop 214917).take 1009).all (okT C12i_cfg (C12i_A 0) 0) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
