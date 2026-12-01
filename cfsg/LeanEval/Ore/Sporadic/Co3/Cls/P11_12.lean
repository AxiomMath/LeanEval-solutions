module

public import LeanEval.Ore.Sporadic.Co3.ClassGlue
public import LeanEval.Ore.Sporadic.Co3.ClassData

public section

namespace CFSG.LeanEval.Ore.Co3S

set_option maxRecDepth 100000 in
@[expose] def pairFX_11_12 : List (Nat × List Nat × List Nat) := [(1, [198, 262], [37, 88]), (2, [34, 147, 164, 193, 194, 198, 200, 262], [27, 34, 37, 38, 88, 199, 223, 238]), (4, [1, 4, 15, 17, 22, 32, 34, 39, 51, 72, 81, 83, 84, 91, 100, 101, 132, 144, 147, 164, 169, 182, 188, 193, 194, 198, 200, 224, 230, 244, 253, 262, 263, 265, 271, 275], [3, 8, 13, 21, 27, 34, 35, 37, 38, 47, 88, 91, 93, 110, 111, 118, 120, 121, 124, 129, 132, 145, 173, 180, 182, 199, 200, 217, 223, 236, 238, 244, 250, 256, 258, 268])]

theorem noconjOK_11_12 : noconjOK (clsWA.getD 11 []) (clsWB.getD 11 []) (clsWA.getD 12 [])
    (clsWB.getD 12 []) 8 pairFX_11_12 = true := by
  set_option maxRecDepth 100000 in
  -- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
  set_option maxHeartbeats 0 in
  decide +kernel

end CFSG.LeanEval.Ore.Co3S
