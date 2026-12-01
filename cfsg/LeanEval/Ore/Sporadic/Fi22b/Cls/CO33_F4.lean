module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO33D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hfor_33_4 : forestOK (cfg (gp33.map fun c => (c, c)) (FXof2 (fx33.map fun t => ((t.1, t.1), t.2, t.2))) cg33 cg33) oA33 4 (oR33.getD 4 []) (oG33.getD 4 []) (oF33.getD 4 []) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
