module

public import LeanEval.Ore.Sporadic.B3B.NineQ3Data

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem Q3_chk0 : chkRange (chkFull (msCay gpQ3) treeQ3 NQ3 RcQ3 RiQ3) 0 16 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.B3B
