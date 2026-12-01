module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO57D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hpw_57 : (pwl2 cg57 cg57 (20 - 1) == (gp57.map fun c => (c, c))) = true := by
  decide +kernel

theorem hfx_57 : fxOK2 (gp57.map fun c => (c, c)) (fx57.map fun t => ((t.1, t.1), t.2, t.2)) = true := by
  decide +kernel

theorem hb_57 : boundB oA57 (clsCent.getD 57 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
