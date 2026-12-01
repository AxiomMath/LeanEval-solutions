module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO27D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_27_1 : repsPart (cfg (gp27.map fun c => (c, c)) (FXof2 (fx27.map fun t => ((t.1, t.1), t.2, t.2))) cg27 cg27) oA27 oR27 1 0 2 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
