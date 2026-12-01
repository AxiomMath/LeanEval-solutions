module

public import LeanEval.Ore.Sporadic.B3B.NineFDef

public import LeanEval.Ore.Sporadic.B3B.NineQ0
public import LeanEval.Ore.Sporadic.B3B.NineH0
public import LeanEval.Ore.Sporadic.B3B.NineReps

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem f0_chk10 : chkRange (fOk repD0 treeQ0 NQ0 treeH0) 1000 1100 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.B3B
