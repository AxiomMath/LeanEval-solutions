module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO33D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hpw_33 : (pwl2 cg33 cg33 (12 - 1) == (gp33.map fun c => (c, c))) = true := by
  decide +kernel

theorem hfx_33 : fxOK2 (gp33.map fun c => (c, c)) (fx33.map fun t => ((t.1, t.1), t.2, t.2)) = true := by
  decide +kernel

theorem hb_33 : boundB oA33 (clsCent.getD 33 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
