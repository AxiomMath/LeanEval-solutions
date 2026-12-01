module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
public import CFSG.Adapters.TauCetiExceptional.EvenAll
public import LeanEval.Ore.Lie.ExcSmall.RoutePCarrier
public import LeanEval.Ore.Lie.ExcSmall.RoutePNMFinal

/-!
# Non-maximal route P on the TauCeti carriers: `E7(5)` and `E6(7)`
-/

public section

namespace CFSG.LeanEval.Ore.ExcSmall

open TauCeti CFSG.Blueprint CFSG.Blueprint.Chevalley

/-- Ore's conjecture for `E₇(5)` on the TauCeti carrier, via a non-maximal-torus route. -/
theorem ore_lie_E7_nonmax (q : TauCeti.PrimePower) (hv : (.E7 q : LieTypeIndex).Valid)
    (hq : q.card = 5) [Finite (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩) = Set.univ := by
  obtain ⟨K, _, _, hK⟩ := exists_field_card q
  obtain ⟨e⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.e7 q hv K hK
  exact commutatorSet_univ_of_mulEquiv e
    (routeNM_adjointQuotient .E7 (Or.inr rfl) K (by simp only [nmGood]; rw [hK, hq]))

/-- Ore's conjecture for `E₆(7)` on the TauCeti carrier, via a non-maximal-torus route. -/
theorem ore_lie_E6_nonmax (q : TauCeti.PrimePower) (hv : (.E6 q : LieTypeIndex).Valid)
    (hq : q.card = 7) [Finite (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩) = Set.univ := by
  obtain ⟨K, _, _, hK⟩ := exists_field_card q
  obtain ⟨e⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.e6 q hv K hK
  exact commutatorSet_univ_of_mulEquiv e
    (routeNM_adjointQuotient .E6 (Or.inl rfl) K (by simp only [nmGood]; rw [hK, hq]))

end CFSG.LeanEval.Ore.ExcSmall
