module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO55D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hfor_55_5 : forestOK (cfg (gp55.map fun c => (c, c)) (FXof2 (fx55.map fun t => ((t.1, t.1), t.2, t.2))) cg55 cg55) oA55 5 (oR55.getD 5 []) (oG55.getD 5 []) (oF55.getD 5 []) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
