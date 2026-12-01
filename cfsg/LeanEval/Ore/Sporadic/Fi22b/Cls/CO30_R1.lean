module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO30D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_30_1 : repsPart (cfg (gp30.map fun c => (c, c)) (FXof2 (fx30.map fun t => ((t.1, t.1), t.2, t.2))) cg30 cg30) oA30 oR30 1 0 640 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
