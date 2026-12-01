module

public import CFSG.Blueprint.NativeSporadic
import LeanEval.Ore.Sporadic.McL.Main

/-! # Ore's conjecture for McL

Every element of the sporadic group McL (in its native carrier `Carrier .McL`) is a commutator. Route: transport to the matrix model `Gp` and the generic certificate framework `ore_of_certs`. Reference: ATLAS of Finite Groups; see BLUEPRINT.md (sporadic certificates).
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic in
/-- Ore's conjecture for the sporadic group `McL`, in its native carrier. -/
theorem ore_sporadic_McL [Finite (Carrier .McL)] [IsSimpleGroup (Carrier .McL)]
    (hnc : ¬ IsMulCommutative (Carrier .McL)) :
    commutatorSet (Carrier .McL) = Set.univ := by
  exact CFSG.LeanEval.Ore.McLS.ore_Carrier_McL

end CFSG.LeanEval.Ore
