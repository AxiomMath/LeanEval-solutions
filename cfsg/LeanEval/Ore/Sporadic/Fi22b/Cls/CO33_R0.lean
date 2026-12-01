module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO33D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_33_0 : repsPart (cfg (gp33.map fun c => (c, c)) (FXof2 (fx33.map fun t => ((t.1, t.1), t.2, t.2))) cg33 cg33) oA33 oR33 0 0 47 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
