module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO24D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_24_4 : repsPart (cfg (gp24.map fun c => (c, c)) (FXof2 (fx24.map fun t => ((t.1, t.1), t.2, t.2))) cg24 cg24) oA24 oR24 4 0 129 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
