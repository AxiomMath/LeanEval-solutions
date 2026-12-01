module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO44D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hpw_44 : (pwl2 cg44 cg44 (12 - 1) == (gp44.map fun c => (c, c))) = true := by
  decide +kernel

theorem hfx_44 : fxOK2 (gp44.map fun c => (c, c)) (fx44.map fun t => ((t.1, t.1), t.2, t.2)) = true := by
  decide +kernel

theorem hb_44 : boundB oA44 (clsCent.getD 44 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
