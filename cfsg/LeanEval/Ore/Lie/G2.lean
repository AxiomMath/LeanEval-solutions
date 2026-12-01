module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
import LeanEval.Ore.Lie.ExcSmall.RoutePCarrier
import LeanEval.Ore.Lie.G2.Small

/-!
# Ore's conjecture for the Lie-type family `G2`

Dispatcher: for `q` satisfying `ExcSmall.routePGood` the result is the parabolic Ellers–Gordeev
route (`ExcSmall.ore_lie_G2_routeP`, regular torus elements in a Levi complement); the remaining
small fields are handled by the dedicated module `G2.Small`. The statement is phrased on the TauCeti
candidate carrier `ValidLieTypeIndex.Group`.
-/

public section

namespace CFSG.LeanEval.Ore

open TauCeti

open Classical in
/-- Ore's conjecture for the Lie-type family `G2`, on the TauCeti candidate carrier. -/
theorem ore_lie_G2 (q : TauCeti.PrimePower) (hv : (.G2 q : LieTypeIndex).Valid)
    [Finite (ValidLieTypeIndex.Group ⟨.G2 q, hv⟩)] [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.G2 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.G2 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.G2 q, hv⟩) = Set.univ :=
  if hq : ExcSmall.routePGood .G2 q.card then ExcSmall.ore_lie_G2_routeP q hv hq hnc
  else g2_small q hv hq hnc

end CFSG.LeanEval.Ore
