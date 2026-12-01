module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO57D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hfor_57_1 : forestOK (cfg (gp57.map fun c => (c, c)) (FXof2 (fx57.map fun t => ((t.1, t.1), t.2, t.2))) cg57 cg57) oA57 1 (oR57.getD 1 []) (oG57.getD 1 []) (oF57.getD 1 []) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
