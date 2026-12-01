module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO53D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_53_2 : repsPart (cfg (gp53.map fun c => (c, c)) (FXof2 (fx53.map fun t => ((t.1, t.1), t.2, t.2))) cg53 cg53) oA53 oR53 2 0 15 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
