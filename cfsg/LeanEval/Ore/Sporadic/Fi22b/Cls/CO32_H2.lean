module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO32D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hpw_32 : (pwl2 cg32 cg32 (10 - 1) == (gp32.map fun c => (c, c))) = true := by
  decide +kernel

theorem hfx_32 : fxOK2 (gp32.map fun c => (c, c)) (fx32.map fun t => ((t.1, t.1), t.2, t.2)) = true := by
  decide +kernel

theorem hb_32 : boundB oA32 (clsCent.getD 32 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
