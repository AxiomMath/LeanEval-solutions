module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
public import CFSG.Adapters.TauCetiExceptional.EvenAll
public import LeanEval.Ore.Lie.ExcSmall.RoutePCarrier
public import LeanEval.Ore.Lie.ExcResidue.E64Skel

/-!
# E6(4) on the TauCeti carrier
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue

open TauCeti CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LeanEval.Ore.ExcSmall

/-- Ore's conjecture for the Lie-type group `E₆(4)` on the TauCeti carrier. -/
theorem ore_lie_E6_four (q : TauCeti.PrimePower) (hv : (.E6 q : LieTypeIndex).Valid)
    (hq : q.card = 4) [Finite (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩) = Set.univ := by
  have hK : Nat.card (GaloisField 2 2) = q.card := by
    rw [GaloisField.card 2 2 (by norm_num), hq]; norm_num
  obtain ⟨br⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.e6 q hv (GaloisField 2 2) hK
  obtain ⟨e⟩ := GF4.ringcard (GaloisField 2 2) (by rw [hK, hq])
  exact commutatorSet_univ_of_mulEquiv br (e6_adjointQuotient_four e)

end CFSG.LeanEval.Ore.ExcResidue
