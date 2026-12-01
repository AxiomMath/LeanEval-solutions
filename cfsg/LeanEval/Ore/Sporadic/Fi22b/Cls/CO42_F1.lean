module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO42D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hfor_42_1 : forestOK (cfg (gp42.map fun c => (c, c)) (FXof2 (fx42.map fun t => ((t.1, t.1), t.2, t.2))) cg42 cg42) oA42 1 (oR42.getD 1 []) (oG42.getD 1 []) (oF42.getD 1 []) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
