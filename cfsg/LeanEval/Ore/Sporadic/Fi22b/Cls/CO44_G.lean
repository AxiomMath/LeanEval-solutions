module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO44D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hgm_44 : ∀ i < 6, (oG44.getD i []).all memK = true := by
  decide +kernel

theorem hgr_44 : ∀ i < 6, gensRest (cfg (gp44.map fun c => (c, c)) (FXof2 (fx44.map fun t => ((t.1, t.1), t.2, t.2))) cg44 cg44) i (oG44.getD i []) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
