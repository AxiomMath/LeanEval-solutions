module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO38D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hpw_38 : (pwl2 cg38 cg38 (6 - 1) == (gp38.map fun c => (c, c))) = true := by
  decide +kernel

theorem hfx_38 : fxOK2 (gp38.map fun c => (c, c)) (fx38.map fun t => ((t.1, t.1), t.2, t.2)) = true := by
  decide +kernel

theorem hb_38 : boundB oA38 (clsCent.getD 38 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
