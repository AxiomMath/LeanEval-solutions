module

public import LeanEval.Ore.Sporadic.B3B.NineCls0Data

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem cls0_chk0 : chkRange (nfAt repD0 treeQ0 nfL0) 0 16 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.B3B
