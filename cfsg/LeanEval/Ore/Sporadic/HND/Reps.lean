module

public import LeanEval.Ore.Sporadic.HNCls.Data

/-!
# HN: class representatives (aliases of `HNCls.Data`; rep `i` = `rwBase i` repeated `rwK i` times)
-/

public section

namespace CFSG.LeanEval.Ore.HND

@[expose] def baseTab : Fin 54 → List ℕ := HNCls.rwBase
@[expose] def kTab : Fin 54 → ℕ := HNCls.rwK

/-- no classes are missing any more -/
@[expose] def tbd (_ : Fin 54) : Bool := false

end CFSG.LeanEval.Ore.HND
