module

public import LeanEval.Ore.Sporadic.HNK.ST15b15cData

set_option maxRecDepth 100000

public section
namespace CFSG.LeanEval.Ore.HNK

open CFSG.Sporadic.HNSchreier

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem ST15b15c_352 : aliveCnt (wA W1T15b15c) (wA W2T15b15c) (wA W2T15b15c) (fun z => wA W2T15b15c (wA W2T15b15c z)) 1056000 3000 = 0 := by
  decide +kernel

end CFSG.LeanEval.Ore.HNK
