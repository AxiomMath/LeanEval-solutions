module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24d.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24d_lv0_c1739 : (((C24d_cfg.Ts 0 C24d_cfg.E.idC).drop 267806).take 154).all (okT C24d_cfg (C24d_A 0) 0) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
