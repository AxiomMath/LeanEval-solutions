module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C12j_lv0_c1345 : (((C12j_cfg.Ts 0 C12j_cfg.E.idC).drop 301280).take 224).all (okT C12j_cfg (C12j_A 0) 0) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
