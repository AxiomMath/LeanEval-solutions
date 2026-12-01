module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
public import LeanEval.Ore.Lie.G2.Small
public import LeanEval.Ore.Lie.ExcSmall.RoutePInst
public import LeanEval.Ore.Lie.ExcResidue.TwoAssembly
public import LeanEval.Ore.Lie.ExcResidue.ThreeAssemblyE8
public import LeanEval.Ore.Lie.ExcSmall.RoutePCarrier
public import LeanEval.Ore.Lie.ExcResidue.Q4Carrier
public import LeanEval.Ore.Lie.ExcResidue.E8Cover

/-!
# E8: the small fields (route P unavailable)

One sorried statement per field.
-/

public section

namespace CFSG.LeanEval.Ore

open TauCeti

/-- Ore for `E8(2)`. -/
theorem e8_two_ore (q : TauCeti.PrimePower) (hv : (.E8 q : LieTypeIndex).Valid)
    (hq : q.card = 2)
    [Finite (ValidLieTypeIndex.Group ⟨.E8 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.E8 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.E8 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.E8 q, hv⟩) = Set.univ := by
  have hK : Nat.card (ZMod 2) = q.card := by rw [hq]; simp
  obtain ⟨e⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.e8 q hv (ZMod 2) hK
  exact ExcSmall.commutatorSet_univ_of_mulEquiv e ExcResidue.e8_two_adjointQuotient

/-- Ore for `E8(3)`. -/
theorem e8_three_ore (q : TauCeti.PrimePower) (hv : (.E8 q : LieTypeIndex).Valid)
    (hq : q.card = 3)
    [Finite (ValidLieTypeIndex.Group ⟨.E8 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.E8 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.E8 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.E8 q, hv⟩) = Set.univ := by
  have hK : Nat.card (ZMod 3) = q.card := by rw [hq]; simp
  obtain ⟨e⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.e8 q hv (ZMod 3) hK
  exact ExcSmall.commutatorSet_univ_of_mulEquiv e ExcResidue.e8_three_adjointQuotient

/-- Ore for `E8(4)`. -/
theorem e8_four_ore (q : TauCeti.PrimePower) (hv : (.E8 q : LieTypeIndex).Valid)
    (hq : q.card = 4)
    [Finite (ValidLieTypeIndex.Group ⟨.E8 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.E8 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.E8 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.E8 q, hv⟩) = Set.univ := by
  exact ExcResidue.ore_lie_E8_four_of_cert q hv hq ExcResidue.E8Data.e8CertFinal

/-- Ore for `E8(q)` when route P is unavailable. -/
theorem e8_small (q : TauCeti.PrimePower) (hv : (.E8 q : LieTypeIndex).Valid)
    (hq : ¬ ExcSmall.routePGood .E8 q.card)
    [Finite (ValidLieTypeIndex.Group ⟨.E8 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.E8 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.E8 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.E8 q, hv⟩) = Set.univ := by
  have h8 : q.card < 8 := by
    simp only [ExcSmall.routePGood] at hq
    omega
  rcases primePower_card_lt_eight q h8 with h | h | h | h | h
  · exact e8_two_ore q hv h hnc
  · exact e8_three_ore q hv h hnc
  · exact e8_four_ore q hv h hnc
  · simp_all [ExcSmall.routePGood]
  · simp_all [ExcSmall.routePGood]

end CFSG.LeanEval.Ore
