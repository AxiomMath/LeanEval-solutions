module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO62D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hpw_62 : (pwl2 cg62 cg62 (18 - 1) == (gp62.map fun c => (c, c))) = true := by
  decide +kernel

theorem hfx_62 : fxOK2 (gp62.map fun c => (c, c)) (fx62.map fun t => ((t.1, t.1), t.2, t.2)) = true := by
  decide +kernel

theorem hb_62 : boundB oA62 (clsCent.getD 62 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
