module

public import CFSG.Blueprint.NativeSporadic
import LeanEval.Ore.Sporadic.BD.Main

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic in
/-- Ore's conjecture for the sporadic group `B`, in its native carrier.

Proved from the priority covering lemma `L0′` (`Local/CoverPrio.lean`); the remaining `sorry`s are the
named inputs of `BD/Inputs.lean` (see `BD/README.md`). -/
theorem ore_sporadic_B [Finite (Carrier .B)] [IsSimpleGroup (Carrier .B)]
    (hnc : ¬ IsMulCommutative (Carrier .B)) :
    commutatorSet (Carrier .B) = Set.univ :=
  BD.commutatorSet_B

end CFSG.LeanEval.Ore
