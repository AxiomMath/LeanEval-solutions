module

public import LeanEval.Ore.Sporadic.B3B.NineQ0Data

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem Q0_chk0 : chkRange (chkFull (msCay gpQ0) treeQ0 NQ0 RcQ0 RiQ0) 0 16 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.B3B
