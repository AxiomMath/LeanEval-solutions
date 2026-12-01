module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO25D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rsliceX_25_2 : repsPart (cfg (gpX25.map fun c => (c, c)) (FXof2 (fxX25.map fun t => ((t.1, t.1), t.2, t.2))) cgX25 cgX25) oAX25 oRX25 2 0 1000000 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
