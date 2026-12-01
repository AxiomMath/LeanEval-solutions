module

public import LeanEval.Ore.Sporadic.Co3.ClassGlue
public import LeanEval.Ore.Sporadic.Co3.ClassData

public section

namespace CFSG.LeanEval.Ore.Co3S

set_option maxRecDepth 100000 in
@[expose] def pairFX_24_25 : List (Nat × List Nat × List Nat) := [(1, [], [])]

theorem noconjOK_24_25 : noconjOK (clsWA.getD 24 []) (clsWB.getD 24 []) (clsWA.getD 25 [])
    (clsWB.getD 25 []) 23 pairFX_24_25 = true := by
  set_option maxRecDepth 100000 in
  -- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
  set_option maxHeartbeats 0 in
  decide +kernel

end CFSG.LeanEval.Ore.Co3S
