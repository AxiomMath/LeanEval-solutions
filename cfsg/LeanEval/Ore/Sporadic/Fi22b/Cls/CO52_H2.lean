module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO52D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hpw_52 : (pwl2 cg52 cg52 (6 - 1) == (gp52.map fun c => (c, c))) = true := by
  decide +kernel

theorem hfx_52 : fxOK2 (gp52.map fun c => (c, c)) (fx52.map fun t => ((t.1, t.1), t.2, t.2)) = true := by
  decide +kernel

theorem hb_52 : boundB oA52 (clsCent.getD 52 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
