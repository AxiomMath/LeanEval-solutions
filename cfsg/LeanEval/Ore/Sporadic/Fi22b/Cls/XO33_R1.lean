module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO33D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rsliceX_33_1 : repsPart (cfg (gpX33.map fun c => (c, c)) (FXof2 (fxX33.map fun t => ((t.1, t.1), t.2, t.2))) cgX33 cgX33) oAX33 oRX33 1 0 1000000 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
