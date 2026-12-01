module

public import LeanEval.Ore.Sporadic.HNK.SC55cData

set_option maxRecDepth 100000

public section
namespace CFSG.LeanEval.Ore.HNK

open CFSG.Sporadic.HNSchreier

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem SC55c_374 : cnt5 (wA WC55c) (wA WC55c) (wA WC55c) tabC55c 1122000 3000 = 34 := by
  decide +kernel

end CFSG.LeanEval.Ore.HNK
