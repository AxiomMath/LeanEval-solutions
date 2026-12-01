module

public import LeanEval.Ore.Sporadic.HNK.SC25aData

set_option maxRecDepth 100000

public section
namespace CFSG.LeanEval.Ore.HNK

open CFSG.Sporadic.HNSchreier

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem SC25a_359 : aliveCnt (wA WC25a) (wA WC25a) (wA WC25a) (fun z => wA WC25a (wA WC25a z)) 1077000 3000 = 0 := by
  decide +kernel

end CFSG.LeanEval.Ore.HNK
