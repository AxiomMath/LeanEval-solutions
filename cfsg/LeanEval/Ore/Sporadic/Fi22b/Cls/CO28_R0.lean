module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO28D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_28_0 : repsPart (cfg (gp28.map fun c => (c, c)) (FXof2 (fx28.map fun t => ((t.1, t.1), t.2, t.2))) cg28 cg28) oA28 oR28 0 0 269 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
