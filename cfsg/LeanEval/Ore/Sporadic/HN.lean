module

public import CFSG.Blueprint.NativeSporadic
import LeanEval.Ore.Sporadic.HND.Transfer

/-!
# Ore's conjecture for the sporadic group `HN`

Public entry point: `ore_sporadic_HN`; the Harada–Norton group `HN` is shown, via the permutation model of `HND`, to have every element a commutator (class-by-class certificate). Reference: the ATLAS of Finite Groups.
-/

public section

namespace CFSG.LeanEval.Ore

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open CFSG.Blueprint.NativeSporadic in
/-- Ore's conjecture for the sporadic group `HN`, in its native carrier. -/
theorem ore_sporadic_HN [Finite (Carrier .HN)] [IsSimpleGroup (Carrier .HN)]
    (hnc : ¬ IsMulCommutative (Carrier .HN)) :
    commutatorSet (Carrier .HN) = Set.univ :=
  HND.commutatorSet_HN

end CFSG.LeanEval.Ore
