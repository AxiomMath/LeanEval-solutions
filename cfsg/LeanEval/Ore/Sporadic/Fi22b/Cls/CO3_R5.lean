module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO3D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_3_5 : repsPart (cfg (gp3.map fun c => (c, c)) (FXof2 (fx3.map fun t => ((t.1, t.1), t.2, t.2))) cg3 cg3) oA3 oR3 5 0 562 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
