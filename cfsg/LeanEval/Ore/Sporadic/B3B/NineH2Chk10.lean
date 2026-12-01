module

public import LeanEval.Ore.Sporadic.B3B.NineH2Data

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem H2_chk10 : chkRange (chkFull (msCay gpH2) treeH2 NH2 RcH2 RiH2) 3000 3300 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.B3B
