module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO61D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hfor_61_5 : forestOK (cfg (gp61.map fun c => (c, c)) (FXof2 (fx61.map fun t => ((t.1, t.1), t.2, t.2))) cg61 cg61) oA61 5 (oR61.getD 5 []) (oG61.getD 5 []) (oF61.getD 5 []) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
