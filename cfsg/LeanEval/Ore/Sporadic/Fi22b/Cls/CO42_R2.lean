module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO42D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_42_2 : repsPart (cfg (gp42.map fun c => (c, c)) (FXof2 (fx42.map fun t => ((t.1, t.1), t.2, t.2))) cg42 cg42) oA42 oR42 2 0 151 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
