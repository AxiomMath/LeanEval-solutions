module

public import LeanEval.Ore.Sporadic.Fi24D.Tabs

/-!
# Fi24-D: kernel check, element orders, classes 85..87
-/

public section

namespace CFSG.LeanEval.Ore.Fi24D

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- Kernel-checked element-order certificate `ordChk` for the class representatives with indices in `[85, 88)`. -/
theorem OrdChk_15 : ∀ i : Fin 108, 85 ≤ i.val → i.val < 88 →
    ordChk (word i) (ordT i) (mvT i) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24D
