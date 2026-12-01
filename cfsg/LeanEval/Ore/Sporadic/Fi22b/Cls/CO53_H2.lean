module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO53D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hpw_53 : (pwl2 cg53 cg53 (9 - 1) == (gp53.map fun c => (c, c))) = true := by
  decide +kernel

theorem hfx_53 : fxOK2 (gp53.map fun c => (c, c)) (fx53.map fun t => ((t.1, t.1), t.2, t.2)) = true := by
  decide +kernel

theorem hb_53 : boundB oA53 (clsCent.getD 53 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
