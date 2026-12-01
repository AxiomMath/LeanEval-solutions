module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO51D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hpw_51 : (pwl2 cg51 cg51 (12 - 1) == (gp51.map fun c => (c, c))) = true := by
  decide +kernel

theorem hfx_51 : fxOK2 (gp51.map fun c => (c, c)) (fx51.map fun t => ((t.1, t.1), t.2, t.2)) = true := by
  decide +kernel

theorem hb_51 : boundB oA51 (clsCent.getD 51 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
