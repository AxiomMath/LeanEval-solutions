module

public import LeanEval.Ore.Sporadic.Fi24Big.Pair.P94_95.Masks

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P94_95_scan_20_16 : rangeOK (redT P94_95_cfg P94_95_M0) 296602 297477 = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
