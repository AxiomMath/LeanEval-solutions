module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO10D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rsliceX_10_0 : repsPart (cfg (gpX10.map fun c => (c, c)) (FXof2 (fxX10.map fun t => ((t.1, t.1), t.2, t.2))) cgX10 cgX10) oAX10 oRX10 0 0 1000000 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
