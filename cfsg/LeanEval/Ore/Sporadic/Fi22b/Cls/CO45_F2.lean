module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO45D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hfor_45_2 : forestOK (cfg (gp45.map fun c => (c, c)) (FXof2 (fx45.map fun t => ((t.1, t.1), t.2, t.2))) cg45 cg45) oA45 2 (oR45.getD 2 []) (oG45.getD 2 []) (oF45.getD 2 []) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
