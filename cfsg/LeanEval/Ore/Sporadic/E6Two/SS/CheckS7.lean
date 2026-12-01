module

public import LeanEval.Ore.Sporadic.E6Two.SSData

public section

namespace CFSG.LeanEval.Ore.E6Two.SSD

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem sch_0_14 : data.schOK 0 14 = true := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem sch_0_15 : data.schOK 0 15 = true := by decide +kernel


end CFSG.LeanEval.Ore.E6Two.SSD
