module

public import LeanEval.Ore.Sporadic.B3B.NineQ2Data

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem Q2_chk0 : chkRange (chkFull (msCay gpQ2) treeQ2 NQ2 RcQ2 RiQ2) 0 128 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.B3B
