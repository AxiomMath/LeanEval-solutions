module

public import CFSG.Blueprint.NativeSporadic
import LeanEval.Ore.Basic
import LeanEval.Ore.Sporadic.ONanD.Transfer

/-! # Ore's conjecture for O'N

Every element of the sporadic group O'N (in its native carrier `Carrier .ONan`) is a commutator. Route: class cover of `ONanD` with the `L₃(7):2` subgroup certificate (`ONan.K`). Reference: ATLAS of Finite Groups; see BLUEPRINT.md (sporadic certificates).
-/

public section

namespace CFSG.LeanEval.Ore

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open CFSG.Blueprint.NativeSporadic in
/-- Ore's conjecture for the sporadic group `ONan`, in its native carrier. -/
theorem ore_sporadic_ONan [Finite (Carrier .ONan)] [IsSimpleGroup (Carrier .ONan)]
    (hnc : ¬ IsMulCommutative (Carrier .ONan)) :
    commutatorSet (Carrier .ONan) = Set.univ := ONanD.commutatorSet_ON

end CFSG.LeanEval.Ore
