module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO17D

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem rslice_17_2 : repsPart (cfg (gp17.map fun c => (c, c)) (FXof2 (fx17.map fun t => ((t.1, t.1), t.2, t.2))) cg17 cg17) oA17 oR17 2 0 205 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
