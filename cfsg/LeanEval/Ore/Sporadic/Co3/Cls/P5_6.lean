module

public import LeanEval.Ore.Sporadic.Co3.ClassGlue
public import LeanEval.Ore.Sporadic.Co3.ClassData

public section

namespace CFSG.LeanEval.Ore.Co3S

set_option maxRecDepth 100000 in
@[expose] def pairFX_5_6 : List (Nat × List Nat × List Nat) := [(1, [126], [126]), (2, [126], [126]), (4, [126], [126]), (5, [4, 15, 53, 64, 94, 126, 131, 142, 162, 164, 165, 169, 186, 211, 242, 266], [4, 15, 53, 64, 94, 126, 131, 142, 162, 164, 165, 169, 186, 211, 242, 266]), (10, [4, 15, 28, 37, 53, 64, 88, 93, 94, 121, 122, 123, 124, 126, 131, 138, 142, 162, 164, 165, 167, 169, 173, 182, 186, 199, 211, 217, 226, 238, 242, 243, 258, 263, 266, 268], [4, 15, 28, 37, 53, 64, 88, 93, 94, 121, 122, 123, 124, 126, 131, 138, 142, 162, 164, 165, 167, 169, 173, 182, 186, 199, 211, 217, 226, 238, 242, 243, 258, 263, 266, 268])]

theorem noconjOK_5_6 : noconjOK (clsWA.getD 5 []) (clsWB.getD 5 []) (clsWA.getD 6 [])
    (clsWB.getD 6 []) 20 pairFX_5_6 = true := by
  set_option maxRecDepth 100000 in
  -- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
  set_option maxHeartbeats 0 in
  decide +kernel

end CFSG.LeanEval.Ore.Co3S
