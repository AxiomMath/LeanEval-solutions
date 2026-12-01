module

public import LeanEval.Ore.Sporadic.Co3.ClassGlue
public import LeanEval.Ore.Sporadic.Co3.ClassData

public section

namespace CFSG.LeanEval.Ore.Co3S

theorem classOK_13 : classOK (clsWA.getD 13 []) (clsWB.getD 13 []) (clsOrd.getD 13 1)
    (clsFX.getD 13 []) (clsA.getD 13 []) (clsCent.getD 13 0) = true := by
  set_option maxRecDepth 100000 in
  -- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
  set_option maxHeartbeats 0 in
  decide +kernel

end CFSG.LeanEval.Ore.Co3S
