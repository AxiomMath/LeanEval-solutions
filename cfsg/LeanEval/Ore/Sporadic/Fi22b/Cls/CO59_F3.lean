module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO59D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hfor_59_3 : forestOK (cfg (gp59.map fun c => (c, c)) (FXof2 (fx59.map fun t => ((t.1, t.1), t.2, t.2))) cg59 cg59) oA59 3 (oR59.getD 3 []) (oG59.getD 3 []) (oF59.getD 3 []) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
