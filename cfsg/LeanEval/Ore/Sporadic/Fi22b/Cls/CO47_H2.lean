module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO47D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hpw_47 : (pwl2 cg47 cg47 (30 - 1) == (gp47.map fun c => (c, c))) = true := by
  decide +kernel

theorem hfx_47 : fxOK2 (gp47.map fun c => (c, c)) (fx47.map fun t => ((t.1, t.1), t.2, t.2)) = true := by
  decide +kernel

theorem hb_47 : boundB oA47 (clsCent.getD 47 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
