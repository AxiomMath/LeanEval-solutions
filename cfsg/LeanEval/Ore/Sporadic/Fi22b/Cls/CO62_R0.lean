module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO62D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_62_0 : repsPart (cfg (gp62.map fun c => (c, c)) (FXof2 (fx62.map fun t => ((t.1, t.1), t.2, t.2))) cg62 cg62) oA62 oR62 0 0 77 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
