module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO14D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_14_1 : repsPart (cfg (gp14.map fun c => (c, c)) (FXof2 (fx14.map fun t => ((t.1, t.1), t.2, t.2))) cg14 cg14) oA14 oR14 1 0 29 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
