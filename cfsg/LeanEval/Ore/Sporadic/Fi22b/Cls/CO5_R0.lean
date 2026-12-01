module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO5D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_5_0 : repsPart (cfg (gp5.map fun c => (c, c)) (FXof2 (fx5.map fun t => ((t.1, t.1), t.2, t.2))) cg5 cg5) oA5 oR5 0 0 191 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
