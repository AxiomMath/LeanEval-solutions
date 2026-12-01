module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO36D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_36_1 : repsPart (cfg (gp36.map fun c => (c, c)) (FXof2 (fx36.map fun t => ((t.1, t.1), t.2, t.2))) cg36 cg36) oA36 oR36 1 0 231 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
