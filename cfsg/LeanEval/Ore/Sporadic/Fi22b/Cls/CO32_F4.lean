module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO32D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hfor_32_4 : forestOK (cfg (gp32.map fun c => (c, c)) (FXof2 (fx32.map fun t => ((t.1, t.1), t.2, t.2))) cg32 cg32) oA32 4 (oR32.getD 4 []) (oG32.getD 4 []) (oF32.getD 4 []) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
