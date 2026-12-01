module

public import LeanEval.Ore.Sporadic.Co3.ClassGlue
public import LeanEval.Ore.Sporadic.Co3.ClassData

public section

namespace CFSG.LeanEval.Ore.Co3S

theorem classOK_6 : classOK (clsWA.getD 6 []) (clsWB.getD 6 []) (clsOrd.getD 6 1)
    (clsFX.getD 6 []) (clsA.getD 6 []) (clsCent.getD 6 0) = true := by
  set_option maxRecDepth 100000 in
  -- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
  set_option maxHeartbeats 0 in
  decide +kernel

end CFSG.LeanEval.Ore.Co3S
