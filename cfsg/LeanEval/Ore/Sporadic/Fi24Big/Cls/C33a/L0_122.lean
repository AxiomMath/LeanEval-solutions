module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C33a.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C33a_lv0_c122 : (((C33a_cfg.Ts 0 C33a_cfg.E.idC).drop 122366).take 1003).all (okT C33a_cfg (C33a_A 0) 0) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
