module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO49D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rsliceX_49_1 : repsPart (cfg (gpX49.map fun c => (c, c)) (FXof2 (fxX49.map fun t => ((t.1, t.1), t.2, t.2))) cgX49 cgX49) oAX49 oRX49 1 0 1000000 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
