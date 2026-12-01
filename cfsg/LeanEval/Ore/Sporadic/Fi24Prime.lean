module

public import CFSG.Blueprint.NativeSporadic
import LeanEval.Ore.Sporadic.Fi24D.Main

/-!
# Ore's conjecture for the sporadic group `Fi24'`

Transports the result `Fi24D.ore_native` (class-by-class certificate argument for `Fi24'`, see
`Sporadic/Fi24D/Main.lean`) to the native carrier `Carrier .Fi24Prime`.
Reference: ATLAS, p. 207 (`Fi24'`).
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic in
/-- Ore's conjecture for the sporadic group `Fi24Prime`, in its native carrier. -/
theorem ore_sporadic_Fi24Prime [Finite (Carrier .Fi24Prime)] [IsSimpleGroup (Carrier .Fi24Prime)]
    (hnc : ¬ IsMulCommutative (Carrier .Fi24Prime)) :
    commutatorSet (Carrier .Fi24Prime) = Set.univ := by
  exact Fi24D.ore_native

end CFSG.LeanEval.Ore
