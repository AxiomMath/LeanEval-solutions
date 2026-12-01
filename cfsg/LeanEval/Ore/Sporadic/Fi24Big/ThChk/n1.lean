module

public import LeanEval.Ore.Sporadic.Fi24Big.ThirdBool

public section

namespace CFSG.LeanEval.Ore.Fi24S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem thc_n1 : rangeOK chkNodeT 25000 50000 = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
