module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO20D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_20_0 : repsPart (cfg (gp20.map fun c => (c, c)) (FXof2 (fx20.map fun t => ((t.1, t.1), t.2, t.2))) cg20 cg20) oA20 oR20 0 0 25 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
