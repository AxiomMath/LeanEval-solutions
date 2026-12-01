module

public import LeanEval.Ore.Sporadic.B3B.NineH0Data

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem H0_chk0 : chkRange (chkFull (msCay gpH0) treeH0 NH0 RcH0 RiH0) 0 300 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.B3B
