module

public import LeanEval.Ore.Sporadic.B3B.NineP3Data

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem P3_chk0 : chkRange (chkFull (msCay gpP3) treeP3 NP3 RcP3 RiP3) 0 81 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.B3B
