module

public import LeanEval.Ore.Sporadic.MLoc.J3A.CkDefs

public section

set_option maxRecDepth 1000000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.J3A

open CFSG.KD.BrFi24

theorem ckw_10_6 : okChunk (letCode LC) 24 (chainW 10) (RS 10) 6 = true := by decide +kernel

end CFSG.LeanEval.Ore.J3A
