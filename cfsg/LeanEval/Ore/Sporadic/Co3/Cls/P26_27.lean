module

public import LeanEval.Ore.Sporadic.Co3.ClassGlue
public import LeanEval.Ore.Sporadic.Co3.ClassData

public section

namespace CFSG.LeanEval.Ore.Co3S

set_option maxRecDepth 100000 in
@[expose] def pairFX_26_27 : List (Nat × List Nat × List Nat) := [(1, [261], [261])]

theorem noconjOK_26_27 : noconjOK (clsWA.getD 26 []) (clsWB.getD 26 []) (clsWA.getD 27 [])
    (clsWB.getD 27 []) 11 pairFX_26_27 = true := by
  set_option maxRecDepth 100000 in
  -- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
  set_option maxHeartbeats 0 in
  decide +kernel

end CFSG.LeanEval.Ore.Co3S
