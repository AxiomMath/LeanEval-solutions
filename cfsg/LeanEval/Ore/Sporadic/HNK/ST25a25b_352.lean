module

public import LeanEval.Ore.Sporadic.HNK.ST25a25bData

set_option maxRecDepth 100000

public section
namespace CFSG.LeanEval.Ore.HNK

open CFSG.Sporadic.HNSchreier

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem ST25a25b_352 : aliveCnt (wA W1T25a25b) (wA W2T25a25b) (wA W2T25a25b) (fun z => wA W2T25a25b (wA W2T25a25b z)) 1056000 3000 = 0 := by
  decide +kernel

end CFSG.LeanEval.Ore.HNK
