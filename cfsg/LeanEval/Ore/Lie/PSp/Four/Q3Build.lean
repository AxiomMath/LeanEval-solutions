module

public import LeanEval.Ore.Lie.PSp.Four.Q3Tab

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.PSp4.Q3Tab

open CFSG.LeanEval.Ore.Sporadic

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem build_ok : build D p d letM par lab idc v0c s = (S, T, W) := by decide +kernel

end CFSG.LeanEval.Ore.PSp4.Q3Tab
