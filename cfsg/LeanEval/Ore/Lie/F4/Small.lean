module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
public import LeanEval.Ore.Lie.G2.Small
public import LeanEval.Ore.Lie.ExcSmall.RoutePInst
public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.Wire
public import LeanEval.Ore.Lie.ExcResidue.F4Three.Wire
public import LeanEval.Ore.Lie.ExcSmall.RoutePCarrier
public import LeanEval.Ore.Lie.ExcResidue.Q4Carrier
public import LeanEval.Ore.Lie.ExcResidue.F4Four.Wire

/-!
# F4: the small fields (route P unavailable)

One sorried statement per field.
-/

public section

namespace CFSG.LeanEval.Ore

open TauCeti

/-- Ore for `F4(2)`. -/
theorem f4_two_ore (q : TauCeti.PrimePower) (hv : (.F4 q : LieTypeIndex).Valid)
    (hq : q.card = 2)
    [Finite (ValidLieTypeIndex.Group ⟨.F4 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.F4 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.F4 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.F4 q, hv⟩) = Set.univ := by
  have hK : Nat.card (ZMod 2) = q.card := by rw [hq]; simp
  obtain ⟨e⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.f4 q hv (ZMod 2) hK
  exact ExcSmall.commutatorSet_univ_of_mulEquiv e ExcResidue.Q2Bit.f4_two_adjointQuotient_closed

/-- Ore for `F4(3)`. -/
theorem f4_three_ore (q : TauCeti.PrimePower) (hv : (.F4 q : LieTypeIndex).Valid)
    (hq : q.card = 3)
    [Finite (ValidLieTypeIndex.Group ⟨.F4 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.F4 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.F4 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.F4 q, hv⟩) = Set.univ := by
  have hK : Nat.card (ZMod 3) = q.card := by rw [hq]; simp
  obtain ⟨e⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.f4 q hv (ZMod 3) hK
  exact ExcSmall.commutatorSet_univ_of_mulEquiv e ExcResidue.F4Three.f4_three_adjointQuotient

/-- Ore for `F4(4)`. -/
theorem f4_four_ore (q : TauCeti.PrimePower) (hv : (.F4 q : LieTypeIndex).Valid)
    (hq : q.card = 4)
    [Finite (ValidLieTypeIndex.Group ⟨.F4 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.F4 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.F4 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.F4 q, hv⟩) = Set.univ := by
  obtain ⟨K, _, _, hK⟩ := ExcSmall.exists_field_card q
  have hK4 : Nat.card K = 4 := hK.trans hq
  haveI := ExcResidue.charP_two_of_card_four hK4
  obtain ⟨e⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.f4 q hv K hK
  exact ExcSmall.commutatorSet_univ_of_mulEquiv e (ExcResidue.F4Four.f4_four_adjointQuotient hK4)

/-- Ore for `F4(q)` when route P is unavailable. -/
theorem f4_small (q : TauCeti.PrimePower) (hv : (.F4 q : LieTypeIndex).Valid)
    (hq : ¬ ExcSmall.routePGood .F4 q.card)
    [Finite (ValidLieTypeIndex.Group ⟨.F4 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.F4 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.F4 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.F4 q, hv⟩) = Set.univ := by
  have h8 : q.card < 8 := by
    simp only [ExcSmall.routePGood] at hq
    omega
  rcases primePower_card_lt_eight q h8 with h | h | h | h | h
  · exact f4_two_ore q hv h hnc
  · exact f4_three_ore q hv h hnc
  · exact f4_four_ore q hv h hnc
  · simp_all [ExcSmall.routePGood]
  · simp_all [ExcSmall.routePGood]

end CFSG.LeanEval.Ore
