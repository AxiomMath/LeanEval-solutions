module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO51D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_51_0 : repsPart (cfg (gp51.map fun c => (c, c)) (FXof2 (fx51.map fun t => ((t.1, t.1), t.2, t.2))) cg51 cg51) oA51 oR51 0 0 75 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
