module

public import LeanEval.Ore.Sporadic.Fi24Big.BulkData

public section

namespace CFSG.LeanEval.Ore.Fi24S

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lab0_chk_14 : chkLab0 280000 20000 = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
