module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO10D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_10_1 : repsPart (cfg (gp10.map fun c => (c, c)) (FXof2 (fx10.map fun t => ((t.1, t.1), t.2, t.2))) cg10 cg10) oA10 oR10 1 0 19 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
