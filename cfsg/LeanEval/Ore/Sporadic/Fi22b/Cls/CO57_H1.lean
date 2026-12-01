module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO57D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hrc_57 : (repC (clsWA.getD 57 []) (clsWB.getD 57 []) == cg57) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
