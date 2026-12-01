module

public import LeanEval.Ore.Sporadic.J4C.Lab

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.J4C

theorem labInv1_4 : labInv F1 800 1000 = true := by decide +kernel

end CFSG.LeanEval.Ore.J4C
