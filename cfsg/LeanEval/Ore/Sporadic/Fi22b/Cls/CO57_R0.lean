module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO57D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_57_0 : repsPart (cfg (gp57.map fun c => (c, c)) (FXof2 (fx57.map fun t => ((t.1, t.1), t.2, t.2))) cg57 cg57) oA57 oR57 0 0 189 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
