module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO40D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hpw_40 : (pwl2 cg40 cg40 (6 - 1) == (gp40.map fun c => (c, c))) = true := by
  decide +kernel

theorem hfx_40 : fxOK2 (gp40.map fun c => (c, c)) (fx40.map fun t => ((t.1, t.1), t.2, t.2)) = true := by
  decide +kernel

theorem hb_40 : boundB oA40 (clsCent.getD 40 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
