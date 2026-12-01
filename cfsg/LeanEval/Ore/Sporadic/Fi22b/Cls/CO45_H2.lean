module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO45D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hpw_45 : (pwl2 cg45 cg45 (12 - 1) == (gp45.map fun c => (c, c))) = true := by
  decide +kernel

theorem hfx_45 : fxOK2 (gp45.map fun c => (c, c)) (fx45.map fun t => ((t.1, t.1), t.2, t.2)) = true := by
  decide +kernel

theorem hb_45 : boundB oA45 (clsCent.getD 45 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
