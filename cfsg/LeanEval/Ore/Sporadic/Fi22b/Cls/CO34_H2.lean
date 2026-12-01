module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO34D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hpw_34 : (pwl2 cg34 cg34 (6 - 1) == (gp34.map fun c => (c, c))) = true := by
  decide +kernel

theorem hfx_34 : fxOK2 (gp34.map fun c => (c, c)) (fx34.map fun t => ((t.1, t.1), t.2, t.2)) = true := by
  decide +kernel

theorem hb_34 : boundB oA34 (clsCent.getD 34 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
