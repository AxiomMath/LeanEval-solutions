module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO55D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hpw_55 : (pwl2 cg55 cg55 (14 - 1) == (gp55.map fun c => (c, c))) = true := by
  decide +kernel

theorem hfx_55 : fxOK2 (gp55.map fun c => (c, c)) (fx55.map fun t => ((t.1, t.1), t.2, t.2)) = true := by
  decide +kernel

theorem hb_55 : boundB oA55 (clsCent.getD 55 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
