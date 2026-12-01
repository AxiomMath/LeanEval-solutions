module

public import CFSG.Blueprint.NativeSporadic
import LeanEval.Ore.Basic
import LeanEval.Ore.Sporadic.Criteria
import LeanEval.Ore.Sporadic.J3.Classes

/-!
# Ore's conjecture for the sporadic group `J3`

Every element of `J3` (order 50232960, native carrier
`CFSG.Blueprint.NativeSporadic.J3`) is a commutator.

Route: class counting by kernel-checked certificate (`J3.J3_commutatorSet`: class representatives of
the permutation model pairwise non-conjugate with centraliser orders), transported along the
native isomorphism `J3Proof.nativeEquivP3`.

Reference: ATLAS of Finite Groups (Conway et al., 1985), p. 82; Ore, *Some remarks on
commutators* (1951).
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic in
/-- Ore's conjecture for the sporadic group `J3`, in its native carrier. -/
theorem ore_sporadic_J3 [Finite (Carrier .J3)] [IsSimpleGroup (Carrier .J3)]
    (hnc : ¬ IsMulCommutative (Carrier .J3)) :
    commutatorSet (Carrier .J3) = Set.univ := by
  exact commutatorSet_eq_univ_of_mulEquiv
    CFSG.ClassicalInvolution.J3Proof.nativeEquivP3 J3.J3_commutatorSet

end CFSG.LeanEval.Ore
