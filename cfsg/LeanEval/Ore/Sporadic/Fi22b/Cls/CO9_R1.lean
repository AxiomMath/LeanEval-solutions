module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO9D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_9_1 : repsPart (cfg (gp9.map fun c => (c, c)) (FXof2 (fx9.map fun t => ((t.1, t.1), t.2, t.2))) cg9 cg9) oA9 oR9 1 0 11 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
