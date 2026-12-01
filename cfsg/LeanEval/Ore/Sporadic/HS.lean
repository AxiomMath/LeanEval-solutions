module

public import CFSG.Blueprint.NativeSporadic
import LeanEval.Ore.Basic
import LeanEval.Ore.Sporadic.HS.CarrierHS

/-! # Ore's conjecture for HS

Every element of the sporadic group HS (in its native carrier `Carrier .HS`) is a commutator. Route: transport to the 1100-point permutation/matrix model `G0` and the class-partition certificate of `HS.HSFinal`. Reference: ATLAS of Finite Groups; see BLUEPRINT.md (sporadic certificates).
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic in
/-- Ore's conjecture for the sporadic group `HS`, in its native carrier. -/
theorem ore_sporadic_HS [Finite (Carrier .HS)] [IsSimpleGroup (Carrier .HS)]
    (hnc : ¬ IsMulCommutative (Carrier .HS)) :
    commutatorSet (Carrier .HS) = Set.univ := by
  exact HS.ore_native

end CFSG.LeanEval.Ore
