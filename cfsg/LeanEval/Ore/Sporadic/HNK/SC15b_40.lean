module

public import LeanEval.Ore.Sporadic.HNK.SC15bData

set_option maxRecDepth 100000

public section
namespace CFSG.LeanEval.Ore.HNK

open CFSG.Sporadic.HNSchreier

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem SC15b_40 : aliveCnt (wA WC15b) (wA WC15b) (wA WC15b) (fun z => wA WC15b (wA WC15b z)) 120000 3000 = 0 := by
  decide +kernel

end CFSG.LeanEval.Ore.HNK
