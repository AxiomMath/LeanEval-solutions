module

public import LeanEval.Ore.Sporadic.HNK.SC25aData

set_option maxRecDepth 100000

public section
namespace CFSG.LeanEval.Ore.HNK

open CFSG.Sporadic.HNSchreier

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem SC25a_0 : aliveCnt (wA WC25a) (wA WC25a) (wA WC25a) (fun z => wA WC25a (wA WC25a z)) 0 3000 = 3 := by
  decide +kernel

end CFSG.LeanEval.Ore.HNK
