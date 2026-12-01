module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO22D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_22_0 : repsPart (cfg (gp22.map fun c => (c, c)) (FXof2 (fx22.map fun t => ((t.1, t.1), t.2, t.2))) cg22 cg22) oA22 oR22 0 0 89 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
