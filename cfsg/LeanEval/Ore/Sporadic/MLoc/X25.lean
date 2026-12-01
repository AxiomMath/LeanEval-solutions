module

public import LeanEval.Ore.Sporadic.MLoc.X25.Glue

/-!
# `X25`: candidates have no element of order divisible by 25

Proved by the route of `BLUEPRINT-X25.md` (`MLoc/X25/{Reduce,GamFacts,Section,Fifth,Cert,Glue}.lean`):
reduce to a fibre `Ω̃ · Q` of `C(5B) → 2.J₂`, symmetric section of `Q/Z` (`w` acts by `-1`), fifth-power
formula `y^5 = z^{q_A(v)}`, and a finite certificate producing a commuting involution.
-/

public section

namespace CFSG.LeanEval.Ore.M

/-- **`X25`**: a candidate has no element of order divisible by 25. -/
theorem X25_holds : X25 := X25_holds'

end CFSG.LeanEval.Ore.M
