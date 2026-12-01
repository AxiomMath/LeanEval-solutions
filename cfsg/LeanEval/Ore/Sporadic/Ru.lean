module

public import CFSG.Blueprint.NativeSporadic
import LeanEval.Ore.Sporadic.RuS.Final
import LeanEval.Ore.Sporadic.Ru.Main

/-! # Ore's conjecture for Ru

Every element of the sporadic group Ru (in its native carrier `Carrier .Ru`) is a commutator. Route: transport from the permutation model `ruP` (4060 points; ATLAS p. 126) proved by the certificates of `Ru.CheckAll`. Reference: ATLAS of Finite Groups; see BLUEPRINT.md (sporadic certificates).
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic in
/-- Ore's conjecture for the sporadic group `Ru`, in its native carrier. -/
theorem ore_sporadic_Ru [Finite (Carrier .Ru)] [IsSimpleGroup (Carrier .Ru)]
    (hnc : ¬ IsMulCommutative (Carrier .Ru)) :
    commutatorSet (Carrier .Ru) = Set.univ :=
  RuS.ore_Carrier_Ru_of_ruP RuS.ore_ruP

end CFSG.LeanEval.Ore
