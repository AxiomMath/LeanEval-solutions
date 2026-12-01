module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO63D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hfor_63_4 : forestOK (cfg (gp63.map fun c => (c, c)) (FXof2 (fx63.map fun t => ((t.1, t.1), t.2, t.2))) cg63 cg63) oA63 4 (oR63.getD 4 []) (oG63.getD 4 []) (oF63.getD 4 []) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
