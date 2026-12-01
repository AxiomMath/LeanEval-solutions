module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO1D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_1_0 : repsPart (cfg (gp1.map fun c => (c, c)) (FXof2 (fx1.map fun t => ((t.1, t.1), t.2, t.2))) cg1 cg1) oA1 oR1 0 0 191 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
