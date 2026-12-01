module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO60D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hpw_60 : (pwl2 cg60 cg60 (9 - 1) == (gp60.map fun c => (c, c))) = true := by
  decide +kernel

theorem hfx_60 : fxOK2 (gp60.map fun c => (c, c)) (fx60.map fun t => ((t.1, t.1), t.2, t.2)) = true := by
  decide +kernel

theorem hb_60 : boundB oA60 (clsCent.getD 60 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
