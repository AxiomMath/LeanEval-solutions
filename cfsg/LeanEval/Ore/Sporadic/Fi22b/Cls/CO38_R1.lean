module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO38D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_38_1 : repsPart (cfg (gp38.map fun c => (c, c)) (FXof2 (fx38.map fun t => ((t.1, t.1), t.2, t.2))) cg38 cg38) oA38 oR38 1 0 202 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
