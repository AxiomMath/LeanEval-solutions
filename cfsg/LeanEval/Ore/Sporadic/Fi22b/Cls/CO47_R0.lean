module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO47D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_47_0 : repsPart (cfg (gp47.map fun c => (c, c)) (FXof2 (fx47.map fun t => ((t.1, t.1), t.2, t.2))) cg47 cg47) oA47 oR47 0 0 153 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
