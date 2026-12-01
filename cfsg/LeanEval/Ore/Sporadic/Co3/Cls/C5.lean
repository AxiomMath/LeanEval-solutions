module

public import LeanEval.Ore.Sporadic.Co3.ClassGlue
public import LeanEval.Ore.Sporadic.Co3.ClassData

public section

namespace CFSG.LeanEval.Ore.Co3S

theorem classOK_5 : classOK (clsWA.getD 5 []) (clsWB.getD 5 []) (clsOrd.getD 5 1)
    (clsFX.getD 5 []) (clsA.getD 5 []) (clsCent.getD 5 0) = true := by
  set_option maxRecDepth 100000 in
  -- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
  set_option maxHeartbeats 0 in
  decide +kernel

end CFSG.LeanEval.Ore.Co3S
