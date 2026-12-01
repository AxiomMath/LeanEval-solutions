module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO11D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rsliceX_11_3 : repsPart (cfg (gpX11.map fun c => (c, c)) (FXof2 (fxX11.map fun t => ((t.1, t.1), t.2, t.2))) cgX11 cgX11) oAX11 oRX11 3 0 1000000 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
