module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO51D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hfor_51_2 : forestOK (cfg (gp51.map fun c => (c, c)) (FXof2 (fx51.map fun t => ((t.1, t.1), t.2, t.2))) cg51 cg51) oA51 2 (oR51.getD 2 []) (oG51.getD 2 []) (oF51.getD 2 []) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
