module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO39D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_39_1 : repsPart (cfg (gp39.map fun c => (c, c)) (FXof2 (fx39.map fun t => ((t.1, t.1), t.2, t.2))) cg39 cg39) oA39 oR39 1 0 187 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
