module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO54D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hpw_54 : (pwl2 cg54 cg54 (18 - 1) == (gp54.map fun c => (c, c))) = true := by
  decide +kernel

theorem hfx_54 : fxOK2 (gp54.map fun c => (c, c)) (fx54.map fun t => ((t.1, t.1), t.2, t.2)) = true := by
  decide +kernel

theorem hb_54 : boundB oA54 (clsCent.getD 54 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
