module

public import LeanEval.Ore.Sporadic.BD.P3A.PermCheck

/-!
# P3A: kernel checks, part 3 — the 19 witness words give the witness permutations `witP`
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem chk_wit : (List.range 19).all (fun i =>
    evalG cc ci dd di (treeWs.getD i []) == witCQ.getD i 0) = true := by decide +kernel

end CFSG.LeanEval.Ore.P3A
