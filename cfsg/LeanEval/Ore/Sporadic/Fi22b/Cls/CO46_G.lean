module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO46D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hgm_46 : ∀ i < 6, (oG46.getD i []).all memK = true := by
  decide +kernel

theorem hgr_46 : ∀ i < 6, gensRest (cfg (gp46.map fun c => (c, c)) (FXof2 (fx46.map fun t => ((t.1, t.1), t.2, t.2))) cg46 cg46) i (oG46.getD i []) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
