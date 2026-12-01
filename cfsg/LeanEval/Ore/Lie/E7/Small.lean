module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
public import LeanEval.Ore.Lie.G2.Small
public import LeanEval.Ore.Lie.ExcSmall.RoutePInst
public import LeanEval.Ore.Lie.ExcResidue.TwoAssembly
public import LeanEval.Ore.Lie.ExcResidue.ThreeAssembly
public import LeanEval.Ore.Lie.ExcSmall.RoutePCarrier
public import LeanEval.Ore.Lie.ExcResidue.Q4Carrier
public import LeanEval.Ore.Lie.ExcResidue.Q4TorusE
public import LeanEval.Ore.Lie.ExcSmall.RoutePNMCarrier

/-!
# E7: the small fields (route P unavailable)

One sorried statement per field.
-/

public section

namespace CFSG.LeanEval.Ore

open TauCeti

/-- Ore for `E7(2)`. -/
theorem e7_two_ore (q : TauCeti.PrimePower) (hv : (.E7 q : LieTypeIndex).Valid)
    (hq : q.card = 2)
    [Finite (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩) = Set.univ := by
  have hK : Nat.card (ZMod 2) = q.card := by rw [hq]; simp
  obtain ⟨e⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.e7 q hv (ZMod 2) hK
  exact ExcSmall.commutatorSet_univ_of_mulEquiv e ExcResidue.e7_two_adjointQuotient

/-- Ore for `E7(3)`. -/
theorem e7_three_ore (q : TauCeti.PrimePower) (hv : (.E7 q : LieTypeIndex).Valid)
    (hq : q.card = 3)
    [Finite (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩) = Set.univ := by
  have hK : Nat.card (ZMod 3) = q.card := by rw [hq]; simp
  obtain ⟨e⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.e7 q hv (ZMod 3) hK
  exact ExcSmall.commutatorSet_univ_of_mulEquiv e ExcResidue.e7_three_adjointQuotient

/-- Ore for `E7(4)`. -/
theorem e7_four_ore (q : TauCeti.PrimePower) (hv : (.E7 q : LieTypeIndex).Valid)
    (hq : q.card = 4)
    [Finite (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩) = Set.univ := by
  exact ExcResidue.ore_lie_E7_four q hv hq (fun K _ _ _ hK => ⟨ExcResidue.q4TorusE7 K hK⟩)

/-- Ore for `E7(5)`. -/
theorem e7_five_ore (q : TauCeti.PrimePower) (hv : (.E7 q : LieTypeIndex).Valid)
    (hq : q.card = 5)
    [Finite (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩) = Set.univ := by
  exact ExcSmall.ore_lie_E7_nonmax q hv hq hnc

/-- Ore for `E7(q)` when route P is unavailable. -/
theorem e7_small (q : TauCeti.PrimePower) (hv : (.E7 q : LieTypeIndex).Valid)
    (hq : ¬ ExcSmall.routePGood .E7 q.card)
    [Finite (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩) = Set.univ := by
  have h8 : q.card < 8 := by
    simp only [ExcSmall.routePGood] at hq
    omega
  rcases primePower_card_lt_eight q h8 with h | h | h | h | h
  · exact e7_two_ore q hv h hnc
  · exact e7_three_ore q hv h hnc
  · exact e7_four_ore q hv h hnc
  · exact e7_five_ore q hv h hnc
  · simp_all [ExcSmall.routePGood]

end CFSG.LeanEval.Ore
