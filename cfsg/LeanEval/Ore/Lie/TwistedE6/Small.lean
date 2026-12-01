module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
public import LeanEval.Ore.Lie.TwistedE6.Five
public import LeanEval.Ore.Lie.TwistedE6.Tiny

/-!
# ²E6(q), small fields: sorried statement (node `x-2E6-small`)
-/

public section

namespace CFSG.LeanEval.Ore

open TauCeti

/-- Small `q ≤ 6` (`q ∈ {2,3,4,5}`): `q = 5` by twisted route P (`twistedE6_five`), the rest is
`twistedE6_tiny`. -/
theorem twistedE6_small (q : TauCeti.PrimePower) (hv : (.twistedE6 q : LieTypeIndex).Valid)
    (hq : q.p ^ q.exponent ≤ 6)
    [Finite (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)] [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩) = Set.univ := by
  by_cases h5 : q.p ^ q.exponent = 5
  · exact twistedE6_five q hv h5 hnc
  · exact twistedE6_tiny q hv hq h5 hnc

end CFSG.LeanEval.Ore
