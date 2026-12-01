module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO58D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hpw_58 : (pwl2 cg58 cg58 (16 - 1) == (gp58.map fun c => (c, c))) = true := by
  decide +kernel

theorem hfx_58 : fxOK2 (gp58.map fun c => (c, c)) (fx58.map fun t => ((t.1, t.1), t.2, t.2)) = true := by
  decide +kernel

theorem hb_58 : boundB oA58 (clsCent.getD 58 0) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
