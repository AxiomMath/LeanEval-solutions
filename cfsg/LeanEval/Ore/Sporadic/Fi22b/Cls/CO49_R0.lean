module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO49D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_49_0 : repsPart (cfg (gp49.map fun c => (c, c)) (FXof2 (fx49.map fun t => ((t.1, t.1), t.2, t.2))) cg49 cg49) oA49 oR49 0 0 31 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
