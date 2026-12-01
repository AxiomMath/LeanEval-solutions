module

public import LeanEval.Ore.Sporadic.HeC.SetsDefs

public section

namespace CFSG.LeanEval.Ore.HeC

open CFSG.Sporadic.He CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.KS.PEnum CFSG.KD.HeOrb CFSG.KC.HeOrb

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem setsOKA_true : setsOKA = true := by decide +kernel

end CFSG.LeanEval.Ore.HeC
