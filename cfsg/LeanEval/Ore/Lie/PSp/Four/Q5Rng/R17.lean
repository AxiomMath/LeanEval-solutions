module

public import LeanEval.Ore.Lie.PSp.Four.Q5Tab

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

public section

namespace CFSG.LeanEval.Ore.PSp4.Q5Tab

open CFSG.LeanEval.Ore.Sporadic

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem rng17 : tabRange D p d w letM par lab idc v0c S T W 1700 100 = true := by decide +kernel

end CFSG.LeanEval.Ore.PSp4.Q5Tab
