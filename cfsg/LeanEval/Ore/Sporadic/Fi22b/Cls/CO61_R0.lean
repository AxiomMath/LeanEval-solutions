module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO61D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_61_0 : repsPart (cfg (gp61.map fun c => (c, c)) (FXof2 (fx61.map fun t => ((t.1, t.1), t.2, t.2))) cg61 cg61) oA61 oR61 0 0 147 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
