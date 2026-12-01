module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
import LeanEval.Ore.Lie.TrialityD4.Reduction
import LeanEval.Ore.Lie.TrialityD4.Gauss
import LeanEval.Ore.Lie.TrialityD4.Small

/-!
# Ore's conjecture for the Lie-type family `trialityD4` (`³D₄(q)`)

For `4 ≤ q` we use the Gauss (Ellers–Gordeev) route of `TrialityD4.Gauss`: a regular element `h`
and unipotent subgroups `U`, `V` with `U * V` meeting every conjugacy class. For `q < 4` the
small groups are treated by certificates in `TrialityD4.Small`.
-/

public section

namespace CFSG.LeanEval.Ore

open TauCeti in
/-- Ore's conjecture for the Lie-type family `trialityD4`, on the TauCeti candidate carrier. -/
theorem ore_lie_trialityD4 (q : TauCeti.PrimePower) (hv : (.trialityD4 q : LieTypeIndex).Valid)
    [Finite (ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩)] [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩) = Set.univ := by
  by_cases hq : 4 ≤ q.card
  · obtain ⟨U, V, h, hU, hV, hG⟩ := trialityD4_gauss_regular q hv hq hnc
    exact commutatorSet_eq_univ_of_gauss_regular U V h hU hV hG
  · exact trialityD4_small q hv hnc (not_le.1 hq)

end CFSG.LeanEval.Ore
