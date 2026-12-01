module

public import LeanEval.Ore.Sporadic.J2Tab

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.Sporadic.J2Tab

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem rng20 : tabRange D p d w letM par lab idc v0c S T W 2000 100 = true := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.J2Tab
