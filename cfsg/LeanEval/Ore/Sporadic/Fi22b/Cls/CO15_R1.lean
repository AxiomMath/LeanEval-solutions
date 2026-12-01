module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO15D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_15_1 : repsPart (cfg (gp15.map fun c => (c, c)) (FXof2 (fx15.map fun t => ((t.1, t.1), t.2, t.2))) cg15 cg15) oA15 oR15 1 0 37 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
