module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
import LeanEval.Ore.Lie.ExcSmall.RoutePCarrier
import LeanEval.Ore.Lie.F4.Small

/-!
# Ore's conjecture for the Lie-type family `F4`

Dispatcher: for `q` satisfying `ExcSmall.routePGood` the result is the parabolic Ellers–Gordeev
route (`ExcSmall.ore_lie_F4_routeP`, regular torus elements in a Levi complement); the remaining
small fields are handled by the dedicated module `F4.Small`. The statement is phrased on the TauCeti
candidate carrier `ValidLieTypeIndex.Group`.
-/

public section

namespace CFSG.LeanEval.Ore

open TauCeti

open Classical in
/-- Ore's conjecture for the Lie-type family `F4`, on the TauCeti candidate carrier. -/
theorem ore_lie_F4 (q : TauCeti.PrimePower) (hv : (.F4 q : LieTypeIndex).Valid)
    [Finite (ValidLieTypeIndex.Group ⟨.F4 q, hv⟩)] [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.F4 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.F4 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.F4 q, hv⟩) = Set.univ :=
  if hq : ExcSmall.routePGood .F4 q.card then ExcSmall.ore_lie_F4_routeP q hv hq hnc
  else f4_small q hv hq hnc

end CFSG.LeanEval.Ore
