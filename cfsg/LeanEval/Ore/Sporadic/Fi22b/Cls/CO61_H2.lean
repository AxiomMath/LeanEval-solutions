module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO61D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hpw_61 : (pwl2 cg61 cg61 (18 - 1) == (gp61.map fun c => (c, c))) = true := by
  decide +kernel

theorem hfx_61 : fxOK2 (gp61.map fun c => (c, c)) (fx61.map fun t => ((t.1, t.1), t.2, t.2)) = true := by
  decide +kernel

theorem hb_61 : boundB oA61 (clsCent.getD 61 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
