module

public import LeanEval.Ore.Sporadic.Co3.ClassGlue
public import LeanEval.Ore.Sporadic.Co3.ClassData

public section

namespace CFSG.LeanEval.Ore.Co3S

set_option maxRecDepth 100000 in
@[expose] def pairFX_28_29 : List (Nat × List Nat × List Nat) := [(1, [261], [261]), (2, [261], [261]), (11, [0, 14, 44, 61, 94, 123, 143, 147, 153, 204, 261, 270], [0, 14, 44, 61, 94, 123, 143, 147, 153, 204, 261, 270])]

theorem noconjOK_28_29 : noconjOK (clsWA.getD 28 []) (clsWB.getD 28 []) (clsWA.getD 29 [])
    (clsWB.getD 29 []) 22 pairFX_28_29 = true := by
  set_option maxRecDepth 100000 in
  -- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
  set_option maxHeartbeats 0 in
  decide +kernel

end CFSG.LeanEval.Ore.Co3S
