module

public import LeanEval.Ore.Sporadic.HeC.SetsNd

public section

namespace CFSG.LeanEval.Ore.HeC

-- Expensive: kernel-checked evaluation of a large certificate (shard 6 of 8 of `fsets_nodup`).
set_option maxHeartbeats 0
set_option maxRecDepth 10000000 in
theorem ndShard_6 : ndShard 6 = true := by decide +kernel

end CFSG.LeanEval.Ore.HeC
