module

public import CFSG.Blueprint.NativeSporadic
import LeanEval.Ore.Sporadic.MLoc.Assembly

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic in
/-- Ore's conjecture for the sporadic group `M`, in its native carrier. -/
theorem ore_sporadic_M [Finite (Carrier .M)] [IsSimpleGroup (Carrier .M)]
    (hnc : ¬ IsMulCommutative (Carrier .M)) :
    commutatorSet (Carrier .M) = Set.univ := by
  obtain ⟨e⟩ := CFSG.RankThree.PartOne.SPOR.mulEquiv_Gmat_of_simple
    (MulEquiv.refl (Carrier .M))
  exact commutatorSet_eq_univ_of_mulEquiv e M.commutatorSet_Gmat_eq_univ

end CFSG.LeanEval.Ore
