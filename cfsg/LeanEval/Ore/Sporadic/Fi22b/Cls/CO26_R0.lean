module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO26D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_26_0 : repsPart (cfg (gp26.map fun c => (c, c)) (FXof2 (fx26.map fun t => ((t.1, t.1), t.2, t.2))) cg26 cg26) oA26 oR26 0 0 139 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
