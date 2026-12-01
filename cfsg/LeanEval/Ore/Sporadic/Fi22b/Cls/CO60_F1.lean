module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO60D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hfor_60_1 : forestOK (cfg (gp60.map fun c => (c, c)) (FXof2 (fx60.map fun t => ((t.1, t.1), t.2, t.2))) cg60 cg60) oA60 1 (oR60.getD 1 []) (oG60.getD 1 []) (oF60.getD 1 []) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
