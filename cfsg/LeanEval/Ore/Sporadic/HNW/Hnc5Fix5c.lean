module

public import LeanEval.Ore.Sporadic.HN5b.OFixChk

/-!
# HN: the FixKit kernel check for the `5c` representative on `Ω₂`

Kept in its own module: the check runs `21` identity planes through the Beneš nets of a
`24`-letter word on `2^21` lanes, which is heavy for the kernel (see `HNW/Hnc5.lean`).
-/

public section

namespace CFSG.LeanEval.Ore.HNW

/-- the word of the `5c` representative (`HNCls.rwBase 10`, `rwK 10 = 1`) -/
@[expose] def rep5cw : List ℕ := [3, 0, 2, 0, 2, 0, 3, 0, 2, 0, 2, 0, 3, 0, 2, 0, 2, 0, 3, 0, 2, 0, 2, 0]

/-- `rep5cw` has no fixed point among the `1539000` lanes of `Ω₂` -/
theorem fix_ok_5c : FixKit.fixOKP 21 1539000 HN5b.LL 4 rep5cw 0 = true := by decide +kernel

end CFSG.LeanEval.Ore.HNW
