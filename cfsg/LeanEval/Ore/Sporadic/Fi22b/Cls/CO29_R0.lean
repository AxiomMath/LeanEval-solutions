module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO29D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_29_0 : repsPart (cfg (gp29.map fun c => (c, c)) (FXof2 (fx29.map fun t => ((t.1, t.1), t.2, t.2))) cg29 cg29) oA29 oR29 0 0 269 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
