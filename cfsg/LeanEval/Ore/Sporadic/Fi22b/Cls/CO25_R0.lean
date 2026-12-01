module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO25D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_25_0 : repsPart (cfg (gp25.map fun c => (c, c)) (FXof2 (fx25.map fun t => ((t.1, t.1), t.2, t.2))) cg25 cg25) oA25 oR25 0 0 71 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
