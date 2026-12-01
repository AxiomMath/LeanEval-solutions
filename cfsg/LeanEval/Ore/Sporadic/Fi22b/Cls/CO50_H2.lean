module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO50D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hpw_50 : (pwl2 cg50 cg50 (4 - 1) == (gp50.map fun c => (c, c))) = true := by
  decide +kernel

theorem hfx_50 : fxOK2 (gp50.map fun c => (c, c)) (fx50.map fun t => ((t.1, t.1), t.2, t.2)) = true := by
  decide +kernel

theorem hb_50 : boundB oA50 (clsCent.getD 50 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
