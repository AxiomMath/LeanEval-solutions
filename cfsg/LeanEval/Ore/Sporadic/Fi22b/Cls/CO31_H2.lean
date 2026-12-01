module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO31D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hpw_31 : (pwl2 cg31 cg31 (15 - 1) == (gp31.map fun c => (c, c))) = true := by
  decide +kernel

theorem hfx_31 : fxOK2 (gp31.map fun c => (c, c)) (fx31.map fun t => ((t.1, t.1), t.2, t.2)) = true := by
  decide +kernel

theorem hb_31 : boundB oA31 (clsCent.getD 31 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
