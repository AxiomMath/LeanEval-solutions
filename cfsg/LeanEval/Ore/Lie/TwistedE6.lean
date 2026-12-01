module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
import LeanEval.Ore.Lie.G2.EllersGordeev
import LeanEval.Ore.Lie.TwistedE6.Small
import LeanEval.Ore.Lie.TwistedE6.G.Final

public section

namespace CFSG.LeanEval.Ore

open TauCeti

/-- **Ellers–Gordeev data for `²E₆(q)`, `q > 6`**, from the Steinberg model
(`TwistedE6/G/Final.lean`: `twistedE6_gaussData_seven`, via the bridge to the carrier,
`e6t_gauss_twisted` and `exists_regular_e6t`). -/
private theorem twistedE6_gaussData (q : TauCeti.PrimePower) (hv : (.twistedE6 q : LieTypeIndex).Valid) (hq : 6 < q.p ^ q.exponent)
    [Finite (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)] [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)) :
    Nonempty (GaussData (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)) :=
  twistedE6_gaussData_seven q hv hq hnc

/-- Ore's conjecture for the Lie-type family `twistedE6`, on the TauCeti candidate carrier. -/
theorem ore_lie_twistedE6 (q : TauCeti.PrimePower) (hv : (.twistedE6 q : LieTypeIndex).Valid)
    [Finite (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)] [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩) = Set.univ := by
  by_cases hq : 6 < q.p ^ q.exponent
  · exact (twistedE6_gaussData q hv hq hnc).some.commutatorSet_eq_univ
  · exact twistedE6_small q hv (not_lt.1 hq) hnc

end CFSG.LeanEval.Ore
