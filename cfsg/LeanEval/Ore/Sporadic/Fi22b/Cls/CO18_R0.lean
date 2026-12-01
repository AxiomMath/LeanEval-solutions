module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO18D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_18_0 : repsPart (cfg (gp18.map fun c => (c, c)) (FXof2 (fx18.map fun t => ((t.1, t.1), t.2, t.2))) cg18 cg18) oA18 oR18 0 0 10 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
