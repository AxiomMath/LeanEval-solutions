module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO35D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_35_4 : repsPartE (cfg (gp35.map fun c => (c, c)) (FXof2 (fx35.map fun t => ((t.1, t.1), t.2, t.2))) cg35 cg35) oA35 oR35 oE35 1 0 56 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
