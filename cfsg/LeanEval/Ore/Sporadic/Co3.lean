module

public import CFSG.Blueprint.NativeSporadic
public import CFSG.Sporadic.Schreier.Co3Faithful
import LeanEval.Ore.Basic
import LeanEval.Ore.Sporadic.Co3.Perm

/-! # Ore's conjecture for Co₃

Every element of the sporadic group Co₃ (in its native carrier `Carrier .Co3`) is a commutator. Route: transport along the 276-point permutation model `co3P` (`Co3.Perm`), proved there by the class-partition certificate. Reference: ATLAS of Finite Groups; see BLUEPRINT.md (sporadic certificates).
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic in
/-- Ore's conjecture for the sporadic group `Co3`, in its native carrier. -/
theorem ore_sporadic_Co3 [Finite (Carrier .Co3)] [IsSimpleGroup (Carrier .Co3)]
    (hnc : ¬ IsMulCommutative (Carrier .Co3)) :
    commutatorSet (Carrier .Co3) = Set.univ :=
  commutatorSet_eq_univ_of_mulEquiv
    (CFSG.Sporadic.Schreier.Co3.co3PermEquiv : CFSG.Blueprint.NativeSporadic.Co3 ≃* _) ore_co3P

end CFSG.LeanEval.Ore
