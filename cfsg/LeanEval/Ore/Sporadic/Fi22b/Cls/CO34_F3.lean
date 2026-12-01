module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO34D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hfor_34_3 : forestOK (cfg (gp34.map fun c => (c, c)) (FXof2 (fx34.map fun t => ((t.1, t.1), t.2, t.2))) cg34 cg34) oA34 3 (oR34.getD 3 []) (oG34.getD 3 []) (oF34.getD 3 []) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
