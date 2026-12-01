module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO11D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_11_0 : repsPart (cfg (gp11.map fun c => (c, c)) (FXof2 (fx11.map fun t => ((t.1, t.1), t.2, t.2))) cg11 cg11) oA11 oR11 0 0 25 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
