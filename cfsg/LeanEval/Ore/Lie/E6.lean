module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
import LeanEval.Ore.Lie.ExcSmall.RoutePCarrier
import LeanEval.Ore.Lie.E6.Small

/-!
# Ore's conjecture for the Lie-type family `E6`

Dispatcher: for `q` satisfying `ExcSmall.routePGood` the result is the parabolic Ellers–Gordeev
route (`ExcSmall.ore_lie_E6_routeP`, regular torus elements in a Levi complement); the remaining
small fields are handled by the dedicated module `E6.Small`. The statement is phrased on the TauCeti
candidate carrier `ValidLieTypeIndex.Group`.
-/

public section

namespace CFSG.LeanEval.Ore

open TauCeti

open Classical in
/-- Ore's conjecture for the Lie-type family `E6`, on the TauCeti candidate carrier. -/
theorem ore_lie_E6 (q : TauCeti.PrimePower) (hv : (.E6 q : LieTypeIndex).Valid)
    [Finite (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩)] [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩) = Set.univ :=
  if hq : ExcSmall.routePGood .E6 q.card then ExcSmall.ore_lie_E6_routeP q hv hq hnc
  else e6_small q hv hq hnc

end CFSG.LeanEval.Ore
