module

public import LeanEval.Ore.Sporadic.Fi23.PairRestr2
public import LeanEval.Ore.Sporadic.Fi23.BigAsm

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

/-- `P`, `Q`: conjugating path codes (products of three transversal elements) -/
@[expose] def P58 : List PA := [(false, 0, 7344), (false, 1, 2836), (false, 2, 11604)]
@[expose] def Q92 : List PA := [(false, 0, 8857), (false, 1, 3389), (false, 2, 1346)]
/-- the fixed points of the conjugate of `92` -/
@[expose] def F92 : List ℕ := [0, 1, 2, 2687, 6281, 23345, 27257]

/-- The path code of the representative of class 58, conjugated by `P58` so as to be in position for the restricted search. -/
@[expose] def c58 : List PA := invPath P58 ++ cs ⟨58, by decide⟩ ++ P58
/-- The path code of the representative of class 92, conjugated by `Q92` so as to be in position for the restricted search. -/
@[expose] def c92 : List PA := invPath Q92 ++ cs ⟨92, by decide⟩ ++ Q92

/-- The conjugating code `P58` is a valid path code. -/
theorem valid_P58 : Fi23Tab.fast.path.Valid P58 := chkValid_sound (by decide +kernel)
/-- The conjugating code `Q92` is a valid path code. -/
theorem valid_Q92 : Fi23Tab.fast.path.Valid Q92 := chkValid_sound (by decide +kernel)

/-- The code `c58` fixes the first three points. -/
theorem fix58 : ∀ i < 3, Fi23Tab.fast.path.ev c58 i = i := by decide +kernel

end CFSG.LeanEval.Ore.Fi23S.Asm
