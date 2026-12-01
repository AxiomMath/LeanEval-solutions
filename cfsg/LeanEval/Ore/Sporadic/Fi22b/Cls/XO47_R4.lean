module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO47D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rsliceX_47_4 : repsPart (cfg (gpX47.map fun c => (c, c)) (FXof2 (fxX47.map fun t => ((t.1, t.1), t.2, t.2))) cgX47 cgX47) oAX47 oRX47 4 0 1000000 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
