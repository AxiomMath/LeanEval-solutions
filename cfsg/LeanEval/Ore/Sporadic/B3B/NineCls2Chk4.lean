module

public import LeanEval.Ore.Sporadic.B3B.NineCls2Data

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem cls2_chk4 : chkRange (nfAt repD2 treeQ2 nfL2) 64 80 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.B3B
