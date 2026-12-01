module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO31D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_31_0 : repsPart (cfg (gp31.map fun c => (c, c)) (FXof2 (fx31.map fun t => ((t.1, t.1), t.2, t.2))) cg31 cg31) oA31 oR31 0 0 153 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
