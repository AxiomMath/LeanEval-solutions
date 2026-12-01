module

public import LeanEval.Ore.Sporadic.M3B.Normal3.CheckBase

/-!
# M-3B P10′: kernel checks of the Sylow/centre certificate (tree)
-/

public section

set_option maxRecDepth 1000000
-- kernel-checked certificate: `decide` over literal word/group data; default heartbeat budget is too small.
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.M3B.N3

theorem tree_ok : elt 0 = cId ∧ ∀ n < 2187, 0 < n → par n < n ∧ lab n < 3 ∧
    elt n = mm (elt (par n)) (pcLit (lab n)) := by decide +kernel

end CFSG.LeanEval.Ore.M3B.N3
