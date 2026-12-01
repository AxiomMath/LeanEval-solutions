module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C18h_lv0_c185 : (((C18h_cfg.Ts 0 C18h_cfg.E.idC).drop 193695).take 1047).all (okT C18h_cfg (C18h_A 0) 0) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
