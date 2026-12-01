module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO23D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_23_0 : repsPart (cfg (gp23.map fun c => (c, c)) (FXof2 (fx23.map fun t => ((t.1, t.1), t.2, t.2))) cg23 cg23) oA23 oR23 0 0 13 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
