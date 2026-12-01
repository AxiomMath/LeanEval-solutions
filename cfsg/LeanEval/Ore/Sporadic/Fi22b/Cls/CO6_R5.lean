module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO6D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_6_5 : repsPart (cfg (gp6.map fun c => (c, c)) (FXof2 (fx6.map fun t => ((t.1, t.1), t.2, t.2))) cg6 cg6) oA6 oR6 5 0 389 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
