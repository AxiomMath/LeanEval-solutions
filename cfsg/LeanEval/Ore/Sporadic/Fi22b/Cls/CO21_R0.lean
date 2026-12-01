module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO21D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_21_0 : repsPart (cfg (gp21.map fun c => (c, c)) (FXof2 (fx21.map fun t => ((t.1, t.1), t.2, t.2))) cg21 cg21) oA21 oR21 0 0 36 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
