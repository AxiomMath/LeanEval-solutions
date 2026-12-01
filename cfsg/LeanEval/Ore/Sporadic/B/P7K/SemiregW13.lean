module

public import LeanEval.Ore.Sporadic.B.P7K.SemiregData

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.P7K

theorem semiregW13 : (((List.range 80640).drop 65520).take 5040).all chkCom = true := by
  decide +kernel

end CFSG.LeanEval.Ore.P7K
