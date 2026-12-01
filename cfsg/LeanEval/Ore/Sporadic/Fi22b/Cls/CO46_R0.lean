module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO46D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_46_0 : repsPart (cfg (gp46.map fun c => (c, c)) (FXof2 (fx46.map fun t => ((t.1, t.1), t.2, t.2))) cg46 cg46) oA46 oR46 0 0 121 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
