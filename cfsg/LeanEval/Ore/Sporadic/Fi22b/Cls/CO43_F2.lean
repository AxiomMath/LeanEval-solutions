module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO43D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hfor_43_2 : forestOK (cfg (gp43.map fun c => (c, c)) (FXof2 (fx43.map fun t => ((t.1, t.1), t.2, t.2))) cg43 cg43) oA43 2 (oR43.getD 2 []) (oG43.getD 2 []) (oF43.getD 2 []) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
