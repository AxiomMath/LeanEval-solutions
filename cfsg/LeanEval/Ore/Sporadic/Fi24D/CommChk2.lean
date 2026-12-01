module

public import LeanEval.Ore.Sporadic.Fi24D.Tabs

/-!
# Fi24-D: kernel check, commutator witnesses, classes 35..52
-/

public section

namespace CFSG.LeanEval.Ore.Fi24D

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- Kernel-checked commutator-witness certificate `commChk` for the class representatives with indices in `[35, 53)`. -/
theorem CommChk_2 : ∀ i : Fin 108, 35 ≤ i.val → i.val < 53 →
    commChk (word i) (commX i) (commY i) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24D
