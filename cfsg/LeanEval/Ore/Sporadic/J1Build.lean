module

public import LeanEval.Ore.Sporadic.J1Tab

public section
namespace CFSG.LeanEval.Ore.Sporadic.J1Tab

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem build_ok : build D p d letM par lab idc v0c s = (S, T, W) := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.J1Tab
