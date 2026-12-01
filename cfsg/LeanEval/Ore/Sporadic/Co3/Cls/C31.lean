module

public import LeanEval.Ore.Sporadic.Co3.ClassGlue
public import LeanEval.Ore.Sporadic.Co3.ClassData

public section

namespace CFSG.LeanEval.Ore.Co3S

theorem classOK_31 : classOK (clsWA.getD 31 []) (clsWB.getD 31 []) (clsOrd.getD 31 1)
    (clsFX.getD 31 []) (clsA.getD 31 []) (clsCent.getD 31 0) = true := by
  set_option maxRecDepth 100000 in
  -- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
  set_option maxHeartbeats 0 in
  decide +kernel

end CFSG.LeanEval.Ore.Co3S
