module

public import LeanEval.Ore.Sporadic.B3B.NineCls2Data

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem cls2_chk7 : chkRange (nfAt repD2 treeQ2 nfL2) 112 128 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.B3B
