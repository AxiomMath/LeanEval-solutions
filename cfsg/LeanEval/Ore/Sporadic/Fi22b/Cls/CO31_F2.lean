module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO31D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hfor_31_2 : forestOK (cfg (gp31.map fun c => (c, c)) (FXof2 (fx31.map fun t => ((t.1, t.1), t.2, t.2))) cg31 cg31) oA31 2 (oR31.getD 2 []) (oG31.getD 2 []) (oF31.getD 2 []) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
