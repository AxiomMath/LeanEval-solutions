module

public import LeanEval.FiveTransitive.LieBCSp
public import LeanEval.FiveTransitive.LieCEvenSmall

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction CFSG.Open

/-- **Node LIE, `PSp(2n, q)`, all `q`**: odd `q` by `not_psp`, even `q` by `not_psp_even`. -/
theorem SocleSetup.not_psp_all {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N) {n p f : ℕ}
    (hmodel : StatedClassicalModel N .PSp n p f) : False := by
  by_cases hp2 : p = 2
  · subst hp2; exact h.not_psp_even hmodel
  · exact h.not_psp hmodel hp2

end CFSG.Applications.LeanEval.FiveTransitive
