module

public import LeanEval.Ore.Sporadic.Fi24D.Tabs

/-!
# Fi24-D: kernel check, commutator witnesses, classes 87..102
-/

public section

namespace CFSG.LeanEval.Ore.Fi24D

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- Kernel-checked commutator-witness certificate `commChk` for the class representatives with indices in `[87, 103)`. -/
theorem CommChk_5 : ∀ i : Fin 108, 87 ≤ i.val → i.val < 103 →
    commChk (word i) (commX i) (commY i) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24D
