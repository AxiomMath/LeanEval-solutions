module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO8D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_8_5 : repsPart (cfg (gp8.map fun c => (c, c)) (FXof2 (fx8.map fun t => ((t.1, t.1), t.2, t.2))) cg8 cg8) oA8 oR8 5 0 18 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
