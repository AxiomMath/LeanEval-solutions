module

public import LeanEval.Ore.Sporadic.M3B.L3B.Exp9Base

/-! L3B piece 3b: kernel check `pow9C (elt n) = cId` for `n ∈ [1458, 2187)`. -/

public section

set_option maxRecDepth 1000000
-- no heartbeat limit: kernel-checked certificate (`decide`/`rfl` over large literal tables) exceeds any fixed budget
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.M3B.N3

theorem pow9_ok_2 : ∀ i < 729, pow9C (elt (1458 + i)) = cId := by decide +kernel

end CFSG.LeanEval.Ore.M3B.N3
