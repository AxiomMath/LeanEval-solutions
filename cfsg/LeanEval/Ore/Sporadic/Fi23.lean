module

public import CFSG.Blueprint.NativeSporadic
public import CFSG.Sporadic.Fi23.Setup
import LeanEval.Ore.Basic
import LeanEval.Ore.Sporadic.Criteria
import LeanEval.Ore.Sporadic.Fi23.Core

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic in
/-- Ore's conjecture for the sporadic group `Fi23`, in its native carrier. -/
theorem ore_sporadic_Fi23 [Finite (Carrier .Fi23)] [IsSimpleGroup (Carrier .Fi23)]
    (hnc : ¬ IsMulCommutative (Carrier .Fi23)) :
    commutatorSet (Carrier .Fi23) = Set.univ := by
  exact Fi23Core.ore_native

end CFSG.LeanEval.Ore
