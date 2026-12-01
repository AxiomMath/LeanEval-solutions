module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO52D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hgm_52 : ∀ i < 6, (oG52.getD i []).all memK = true := by
  decide +kernel

theorem hgr_52 : ∀ i < 6, gensRest (cfg (gp52.map fun c => (c, c)) (FXof2 (fx52.map fun t => ((t.1, t.1), t.2, t.2))) cg52 cg52) i (oG52.getD i []) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
