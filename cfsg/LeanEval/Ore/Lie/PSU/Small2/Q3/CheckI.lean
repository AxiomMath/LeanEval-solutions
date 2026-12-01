module

public import LeanEval.Ore.Lie.PSU.Small2.Q3.Check
public import LeanEval.Ore.Lie.PSU.Small2.Q3.Data

public section

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.SUn.Small2.Q3

theorem cycI_ok : CycOK 2 2 5 6 2 3 7 cycI := by decide +kernel

theorem rkI_ok : RkOK 1 2 5 6 2 3 7 rkI := by decide +kernel

theorem p0I_ok : fe 2 = -(fe 2 * fe 2) := by decide +kernel

end CFSG.LeanEval.Ore.SUn.Small2.Q3
