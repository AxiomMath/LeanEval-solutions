module

public import LeanEval.Ore.Lie.PSU.Small2.Q3.Check
public import LeanEval.Ore.Lie.PSU.Small2.Q3.Data

public section

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.SUn.Small2.Q3

theorem cycII_ok : CycOK 1 2 5 6 1 3 5 cycII := by decide +kernel

theorem rkII_ok : RkOK 2 2 5 6 1 3 5 rkII := by decide +kernel

theorem p0II_ok : fe 1 = -(fe 2 * fe 1) := by decide +kernel

end CFSG.LeanEval.Ore.SUn.Small2.Q3
