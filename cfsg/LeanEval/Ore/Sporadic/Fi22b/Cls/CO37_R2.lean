module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO37D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_37_2 : repsPart (cfg (gp37.map fun c => (c, c)) (FXof2 (fx37.map fun t => ((t.1, t.1), t.2, t.2))) cg37 cg37) oA37 oR37 2 0 345 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
