module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO58D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hfor_58_1 : forestOK (cfg (gp58.map fun c => (c, c)) (FXof2 (fx58.map fun t => ((t.1, t.1), t.2, t.2))) cg58 cg58) oA58 1 (oR58.getD 1 []) (oG58.getD 1 []) (oF58.getD 1 []) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
