module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO44D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_44_0 : repsPart (cfg (gp44.map fun c => (c, c)) (FXof2 (fx44.map fun t => ((t.1, t.1), t.2, t.2))) cg44 cg44) oA44 oR44 0 0 105 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
