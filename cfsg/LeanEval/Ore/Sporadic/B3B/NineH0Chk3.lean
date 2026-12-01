module

public import LeanEval.Ore.Sporadic.B3B.NineH0Data

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem H0_chk3 : chkRange (chkFull (msCay gpH0) treeH0 NH0 RcH0 RiH0) 900 1200 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.B3B
