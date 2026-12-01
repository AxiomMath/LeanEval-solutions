module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO59D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_59_0 : repsPart (cfg (gp59.map fun c => (c, c)) (FXof2 (fx59.map fun t => ((t.1, t.1), t.2, t.2))) cg59 cg59) oA59 oR59 0 0 119 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
