module

public import LeanEval.Ore.Sporadic.HNK.Defs2

set_option maxRecDepth 100000

public section
namespace CFSG.LeanEval.Ore.HNK

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem D2_0 : chkD2 0 660 = true := by decide +kernel

end CFSG.LeanEval.Ore.HNK
