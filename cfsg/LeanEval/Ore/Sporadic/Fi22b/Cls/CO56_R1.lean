module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO56D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_56_1 : repsPart (cfg (gp56.map fun c => (c, c)) (FXof2 (fx56.map fun t => ((t.1, t.1), t.2, t.2))) cg56 cg56) oA56 oR56 1 0 613 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
