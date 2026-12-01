module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO46D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hpw_46 : (pwl2 cg46 cg46 (10 - 1) == (gp46.map fun c => (c, c))) = true := by
  decide +kernel

theorem hfx_46 : fxOK2 (gp46.map fun c => (c, c)) (fx46.map fun t => ((t.1, t.1), t.2, t.2)) = true := by
  decide +kernel

theorem hb_46 : boundB oA46 (clsCent.getD 46 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
