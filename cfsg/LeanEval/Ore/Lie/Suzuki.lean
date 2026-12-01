module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
import LeanEval.Ore.Basic
import LeanEval.Ore.Lie.SuzukiCore
public import CFSG.RankThree.PartTwo.Sec4.Census.BridgeSuzuki

/-!
# Ore's conjecture for the Suzuki groups `Sz(2^(2m+1))`

Transports the explicit matrix model of `SuzukiCore` (`suzukiGroup a K`) along the isomorphism
from the TauCeti carrier supplied by `suzukiModel_of_index` (`BridgeSuzuki`), via
`commutatorSet_eq_univ_of_mulEquiv`.
-/

public section

namespace CFSG.LeanEval.Ore

open TauCeti in
/-- Ore's conjecture for the Lie-type family `suzuki`, on the TauCeti candidate carrier. -/
theorem ore_lie_suzuki (m : ℕ) (hv : (.suzuki m : LieTypeIndex).Valid)
    [Finite (ValidLieTypeIndex.Group ⟨.suzuki m, hv⟩)] [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.suzuki m, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.suzuki m, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.suzuki m, hv⟩) = Set.univ := by
  obtain ⟨-, a, ha, K, i1, i2, hfa, hK, ⟨f⟩⟩ :=
    CFSG.RankThree.PartTwo.Sec4.Census.suzukiModel_of_index m hv
  rw [hfa] at hK
  exact commutatorSet_eq_univ_of_mulEquiv f (SuzukiCore.commutatorSet_eq_univ hK ha)

end CFSG.LeanEval.Ore
