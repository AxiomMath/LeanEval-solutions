module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO59D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hpw_59 : (pwl2 cg59 cg59 (16 - 1) == (gp59.map fun c => (c, c))) = true := by
  decide +kernel

theorem hfx_59 : fxOK2 (gp59.map fun c => (c, c)) (fx59.map fun t => ((t.1, t.1), t.2, t.2)) = true := by
  decide +kernel

theorem hb_59 : boundB oA59 (clsCent.getD 59 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
