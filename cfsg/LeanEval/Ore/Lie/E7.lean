module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
import LeanEval.Ore.Lie.ExcSmall.RoutePCarrier
import LeanEval.Ore.Lie.E7.Small

/-!
# Ore's conjecture for the Lie-type family `E7`

Dispatcher: for `q` satisfying `ExcSmall.routePGood` the result is the parabolic Ellers–Gordeev
route (`ExcSmall.ore_lie_E7_routeP`, regular torus elements in a Levi complement); the remaining
small fields are handled by the dedicated module `E7.Small`. The statement is phrased on the TauCeti
candidate carrier `ValidLieTypeIndex.Group`.
-/

public section

namespace CFSG.LeanEval.Ore

open TauCeti

open Classical in
/-- Ore's conjecture for the Lie-type family `E7`, on the TauCeti candidate carrier. -/
theorem ore_lie_E7 (q : TauCeti.PrimePower) (hv : (.E7 q : LieTypeIndex).Valid)
    [Finite (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩)] [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩) = Set.univ :=
  if hq : ExcSmall.routePGood .E7 q.card then ExcSmall.ore_lie_E7_routeP q hv hq hnc
  else e7_small q hv hq hnc

end CFSG.LeanEval.Ore
