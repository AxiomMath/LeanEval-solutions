module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
public import LeanEval.Ore.Lie.G2.Small
public import LeanEval.Ore.Lie.ExcSmall.RoutePInst
public import LeanEval.Ore.Lie.ExcSmall.RoutePNMCarrier
public import LeanEval.Ore.Lie.ExcResidue.E64Carrier
public import LeanEval.Ore.Lie.ExcResidue.E6ThreeAssembly
public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.Wire
public import LeanEval.Ore.Lie.ExcSmall.RoutePCarrier

/-!
# E6: the small fields (route P unavailable)

One sorried statement per field.
-/

public section

namespace CFSG.LeanEval.Ore

open TauCeti

/-- Ore for `E6(2)`. -/
theorem e6_two_ore (q : TauCeti.PrimePower) (hv : (.E6 q : LieTypeIndex).Valid)
    (hq : q.card = 2)
    [Finite (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩) = Set.univ := by
  have hK : Nat.card (ZMod 2) = q.card := by rw [hq]; simp
  obtain ⟨e⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.e6 q hv (ZMod 2) hK
  exact ExcSmall.commutatorSet_univ_of_mulEquiv e ExcResidue.Q2Bit.e6_two_adjointQuotient_closed

/-- Ore for `E6(3)`. -/
theorem e6_three_ore (q : TauCeti.PrimePower) (hv : (.E6 q : LieTypeIndex).Valid)
    (hq : q.card = 3)
    [Finite (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩) = Set.univ := by
  have hK : Nat.card (ZMod 3) = q.card := by rw [hq]; simp
  obtain ⟨e⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.e6 q hv (ZMod 3) hK
  exact ExcSmall.commutatorSet_univ_of_mulEquiv e ExcResidue.E6Three.e6_three_adjointQuotient

/-- Ore for `E6(4)`. -/
theorem e6_four_ore (q : TauCeti.PrimePower) (hv : (.E6 q : LieTypeIndex).Valid)
    (hq : q.card = 4)
    [Finite (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩) = Set.univ := by
  exact ExcResidue.ore_lie_E6_four q hv hq hnc

/-- Ore for `E6(7)`. -/
theorem e6_seven_ore (q : TauCeti.PrimePower) (hv : (.E6 q : LieTypeIndex).Valid)
    (hq : q.card = 7)
    [Finite (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩) = Set.univ := by
  exact ExcSmall.ore_lie_E6_nonmax q hv hq hnc

/-- Ore for `E6(q)` when route P is unavailable. -/
theorem e6_small (q : TauCeti.PrimePower) (hv : (.E6 q : LieTypeIndex).Valid)
    (hq : ¬ ExcSmall.routePGood .E6 q.card)
    [Finite (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩) = Set.univ := by
  have h8 : q.card < 8 := by
    simp only [ExcSmall.routePGood] at hq
    omega
  rcases primePower_card_lt_eight q h8 with h | h | h | h | h
  · exact e6_two_ore q hv h hnc
  · exact e6_three_ore q hv h hnc
  · exact e6_four_ore q hv h hnc
  · simp_all [ExcSmall.routePGood]
  · exact e6_seven_ore q hv h hnc

end CFSG.LeanEval.Ore
