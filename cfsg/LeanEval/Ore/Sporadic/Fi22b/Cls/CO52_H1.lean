module

public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO52D
public import LeanEval.Ore.Sporadic.Fi22b.Member

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem hrc_52 : (repC (clsWA.getD 52 []) (clsWB.getD 52 []) == cg52) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi22S
