module

public import LeanEval.Ore.Sporadic.B3B.NineH3Data

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem H3_chk1 : chkRange (chkFull (msCay gpH3) treeH3 NH3 RcH3 RiH3) 300 432 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.B3B
