module

public import LeanEval.Ore.Sporadic.M3B.Normal3.CheckBase

/-!
# M-3B P10′: kernel checks of the Sylow/centre certificate (closed)
-/

public section

set_option maxRecDepth 1000000
-- kernel-checked certificate: `decide` over literal word/group data; default heartbeat budget is too small.
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.M3B.N3

theorem closed_ok : ∀ n < 2187, ∀ i < 3, idx n i < 2187 ∧ elt (idx n i) = mm (elt n) (pcLit i) := by
  decide +kernel

end CFSG.LeanEval.Ore.M3B.N3
