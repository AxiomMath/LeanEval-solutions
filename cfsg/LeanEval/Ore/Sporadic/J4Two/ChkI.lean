module

public import LeanEval.Ore.Sporadic.J4Two.Checks

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0
set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.J4Two

theorem chkId_true : chkId = true := by decide +kernel

theorem chkLen_true : chkLen = true := by decide +kernel

end CFSG.LeanEval.Ore.J4Two
