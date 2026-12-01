module

public import LeanEval.Ore.Sporadic.Co3.ClassGlue
public import LeanEval.Ore.Sporadic.Co3.ClassData

public section

namespace CFSG.LeanEval.Ore.Co3S

theorem classOK_28 : classOK (clsWA.getD 28 []) (clsWB.getD 28 []) (clsOrd.getD 28 1)
    (clsFX.getD 28 []) (clsA.getD 28 []) (clsCent.getD 28 0) = true := by
  set_option maxRecDepth 100000 in
  -- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
  set_option maxHeartbeats 0 in
  decide +kernel

end CFSG.LeanEval.Ore.Co3S
