module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO43D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hpw_43 : (pwl2 cg43 cg43 (12 - 1) == (gp43.map fun c => (c, c))) = true := by
  decide +kernel

theorem hfx_43 : fxOK2 (gp43.map fun c => (c, c)) (fx43.map fun t => ((t.1, t.1), t.2, t.2)) = true := by
  decide +kernel

theorem hb_43 : boundB oA43 (clsCent.getD 43 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
