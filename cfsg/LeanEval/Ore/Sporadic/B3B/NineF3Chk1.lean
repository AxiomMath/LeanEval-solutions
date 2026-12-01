module

public import LeanEval.Ore.Sporadic.B3B.NineFDef

public import LeanEval.Ore.Sporadic.B3B.NineQ3
public import LeanEval.Ore.Sporadic.B3B.NineH3
public import LeanEval.Ore.Sporadic.B3B.NineReps

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem f3_chk1 : chkRange (fOk repD3 treeQ3 NQ3 treeH3) 100 200 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.B3B
