module

public import LeanEval.Ore.Sporadic.HNK.SC19aData

set_option maxRecDepth 100000

public section
namespace CFSG.LeanEval.Ore.HNK

open CFSG.Sporadic.HNSchreier

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem SC19a_371 : aliveCnt (wA WC19a) (wA WC19a) (wA WC19a) (fun z => wA WC19a (wA WC19a z)) 1113000 3000 = 0 := by
  decide +kernel

end CFSG.LeanEval.Ore.HNK
