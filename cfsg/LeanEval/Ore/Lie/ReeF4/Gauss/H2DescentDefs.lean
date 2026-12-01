module

public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Defs

/-!
# `ree4_h2`: descent stage

For `x` with `x 0 = x 1 = x 2 = 0` and no A-string: stage `0` if `x4, x7` or `x10 ≠ 0`; stage `1` if
`x6` or `x11 ≠ 0`; stage `2` otherwise (only `x8` can be nonzero).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

variable {K : Type} [Field K]

open Classical in
/-- Descent stage. -/
@[expose] def ree4Stage (x : Fin 12 → K) : ℕ :=
  if x 4 ≠ 0 ∨ x 7 ≠ 0 ∨ x 10 ≠ 0 then 0 else if x 6 ≠ 0 ∨ x 11 ≠ 0 then 1 else 2

end CFSG.LeanEval.Ore
