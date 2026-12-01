module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO64D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_64_4 : repsPart (cfg (gp64.map fun c => (c, c)) (FXof2 (fx64.map fun t => ((t.1, t.1), t.2, t.2))) cg64 cg64) oA64 oR64 0 105 24 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
