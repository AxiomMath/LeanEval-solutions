module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27b.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C27b_lv0_c280 : (((C27b_cfg.Ts 0 C27b_cfg.E.idC).drop 138600).take 495).all (okT C27b_cfg (C27b_A 0) 0) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
