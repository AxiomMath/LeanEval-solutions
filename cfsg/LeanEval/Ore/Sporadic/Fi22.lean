module

public import CFSG.Blueprint.NativeSporadic
public import CFSG.Monster.B.Fischer.Fi22Faithful
import LeanEval.Ore.Basic
import LeanEval.Ore.Sporadic.Fi22b.Perm

/-!
# Ore's conjecture for the sporadic group `Fi22`

Transports `ore_fi22P` (the 3510-point permutation model, proved in `Fi22b/`) to the native
carrier `Carrier .Fi22` of the blueprint along the isomorphism `fi22PermEquiv`.
Reference: ATLAS, p. 163 (`Fi22`).
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic in
/-- Ore's conjecture for the sporadic group `Fi22`, in its native carrier. -/
theorem ore_sporadic_Fi22 [Finite (Carrier .Fi22)] [IsSimpleGroup (Carrier .Fi22)]
    (hnc : ¬ IsMulCommutative (Carrier .Fi22)) :
    commutatorSet (Carrier .Fi22) = Set.univ :=
  commutatorSet_eq_univ_of_mulEquiv
    (CFSG.Monster.B.Fischer.fi22PermEquiv : CFSG.Blueprint.NativeSporadic.Fi22 ≃* _) ore_fi22P

end CFSG.LeanEval.Ore
