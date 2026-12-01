module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO63D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hpw_63 : (pwl2 cg63 cg63 (18 - 1) == (gp63.map fun c => (c, c))) = true := by
  decide +kernel

theorem hfx_63 : fxOK2 (gp63.map fun c => (c, c)) (fx63.map fun t => ((t.1, t.1), t.2, t.2)) = true := by
  decide +kernel

theorem hb_63 : boundB oA63 (clsCent.getD 63 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
