module

public import LeanEval.Ore.Sporadic.Fi24Big.ThirdBool

public section

namespace CFSG.LeanEval.Ore.Fi24S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem thc_o3 : rangeOK chkOutT 105000 140000 = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
