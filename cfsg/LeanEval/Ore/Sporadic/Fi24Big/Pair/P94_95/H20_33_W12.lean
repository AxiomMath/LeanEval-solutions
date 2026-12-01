module

public import LeanEval.Ore.Sporadic.Fi24Big.Pair.P94_95.H20_33_Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P94_95_win_20_33_12 : rangeOK (win3 P94_95_cfg P94_95_x2_20_33) 18000 19500 = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
