module

public import LeanEval.Ore.Sporadic.B3B.NineFDef

public import LeanEval.Ore.Sporadic.B3B.NineQ2
public import LeanEval.Ore.Sporadic.B3B.NineH2
public import LeanEval.Ore.Sporadic.B3B.NineReps

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem f2_chk20 : chkRange (fOk repD2 treeQ2 NQ2 treeH2) 2000 2100 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.B3B
