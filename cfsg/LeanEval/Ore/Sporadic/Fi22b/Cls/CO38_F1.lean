module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO38D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hfor_38_1 : forestOK (cfg (gp38.map fun c => (c, c)) (FXof2 (fx38.map fun t => ((t.1, t.1), t.2, t.2))) cg38 cg38) oA38 1 (oR38.getD 1 []) (oG38.getD 1 []) (oF38.getD 1 []) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
