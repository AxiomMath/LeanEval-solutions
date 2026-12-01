module

public import LeanEval.Ore.Sporadic.HNK.ST55c5dData

set_option maxRecDepth 100000

public section
namespace CFSG.LeanEval.Ore.HNK

open CFSG.Sporadic.HNSchreier

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem ST55c5d_374 : cnt5 (wA W1T55c5d) (wA W2T55c5d) (wA W2T55c5d) tabT55c5d 1122000 3000 = 0 := by
  decide +kernel

end CFSG.LeanEval.Ore.HNK
