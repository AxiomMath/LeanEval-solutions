module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO51D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rsliceX_51_0 : repsPart (cfg (gpX51.map fun c => (c, c)) (FXof2 (fxX51.map fun t => ((t.1, t.1), t.2, t.2))) cgX51 cgX51) oAX51 oRX51 0 0 1000000 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
