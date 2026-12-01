module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
import LeanEval.Ore.Lie.ReeF4.Transfer
import LeanEval.Ore.Lie.ReeF4.Core
import LeanEval.Ore.Lie.ReeF4.Small

public section

namespace CFSG.LeanEval.Ore

open TauCeti in
/-- Ore's conjecture for the Lie-type family `reeF4`, on the TauCeti candidate carrier. -/
theorem ore_lie_reeF4 (m : ℕ) (hv : (.reeF4 m : LieTypeIndex).Valid)
    [Finite (ValidLieTypeIndex.Group ⟨.reeF4 m, hv⟩)] [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.reeF4 m, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.reeF4 m, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.reeF4 m, hv⟩) = Set.univ := by
  have hm : 1 ≤ m := (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  refine ore_of_reeGamma_F4 m hv hm fun K _ _ _ hK => ?_
  rcases Nat.lt_or_ge m 2 with h | h
  · obtain rfl : m = 1 := by omega
    exact ore_reeFixed_F4_m1 hK
  · exact ore_reeFixed_F4 h hK

end CFSG.LeanEval.Ore
