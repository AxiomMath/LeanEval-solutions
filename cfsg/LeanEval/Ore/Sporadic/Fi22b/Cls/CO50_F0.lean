module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO50D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hfor_50_0 : forestOK (cfg (gp50.map fun c => (c, c)) (FXof2 (fx50.map fun t => ((t.1, t.1), t.2, t.2))) cg50 cg50) oA50 0 (oR50.getD 0 []) (oG50.getD 0 []) (oF50.getD 0 []) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
