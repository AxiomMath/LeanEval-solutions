module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO19D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_19_2 : repsPart (cfg (gp19.map fun c => (c, c)) (FXof2 (fx19.map fun t => ((t.1, t.1), t.2, t.2))) cg19 cg19) oA19 oR19 2 0 3 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
