module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO13D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_13_5 : repsPartE (cfg (gp13.map fun c => (c, c)) (FXof2 (fx13.map fun t => ((t.1, t.1), t.2, t.2))) cg13 cg13) oA13 oR13 oE13 3 0 278 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
