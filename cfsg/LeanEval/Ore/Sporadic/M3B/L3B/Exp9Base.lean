module

public import LeanEval.Ore.Sporadic.M3B.Normal3.Main

/-! L3B piece 3b: codes of `x²` and `x⁹` (base for the kernel check of `P̄`). -/

@[expose] public section

set_option maxRecDepth 1000000
-- no heartbeat limit: kernel-checked certificate (`decide`/`rfl` over large literal tables) exceeds any fixed budget
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.M3B.N3

/-- code of `x²` -/
def sqC (x : ℕ) : ℕ := mm x x

/-- code of `x^9 = ((x²)²)² x` -/
def pow9C (x : ℕ) : ℕ := mm (sqC (sqC (sqC x))) x

end CFSG.LeanEval.Ore.M3B.N3
