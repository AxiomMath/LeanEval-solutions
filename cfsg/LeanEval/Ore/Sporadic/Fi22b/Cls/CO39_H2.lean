module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO39D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hpw_39 : (pwl2 cg39 cg39 (12 - 1) == (gp39.map fun c => (c, c))) = true := by
  decide +kernel

theorem hfx_39 : fxOK2 (gp39.map fun c => (c, c)) (fx39.map fun t => ((t.1, t.1), t.2, t.2)) = true := by
  decide +kernel

theorem hb_39 : boundB oA39 (clsCent.getD 39 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
