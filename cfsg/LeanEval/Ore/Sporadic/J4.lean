module

public import CFSG.Blueprint.NativeSporadic
import LeanEval.Ore.Basic
import LeanEval.Ore.Sporadic.J4D.Main

/-!
# Ore's conjecture for the sporadic group `J4`

Public entry point: `ore_sporadic_J4`; the Janko group `J4` is shown to have every element a commutator (class-by-class certificate, `J4D`). Reference: the ATLAS of Finite Groups.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic in
/-- Ore's conjecture for the sporadic group `J4`, in its native carrier.

Proved from the priority covering lemma `L0′` (`Local/CoverPrio.lean`) with `H₂ = Hj = 2^11:M24`; the
remaining `sorry`s are the named inputs of `J4D/Inputs.lean` (see `J4D/README.md`). -/
theorem ore_sporadic_J4 [Finite (Carrier .J4)] [IsSimpleGroup (Carrier .J4)]
    (hnc : ¬ IsMulCommutative (Carrier .J4)) :
    commutatorSet (Carrier .J4) = Set.univ :=
  commutatorSet_eq_univ_of_mulEquiv (G := CFSG.Blueprint.NativeSporadic.J4)
    (H := CFSG.Sporadic.J4.J) (CFSG.Sporadic.J4.seedEquiv CFSG.Sporadic.J4.j4Facts.mat)
    J4D.commutatorSet_J

end CFSG.LeanEval.Ore
