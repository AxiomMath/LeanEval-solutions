module

public import CFSG.Blueprint.NativeSporadic
import LeanEval.Ore.Basic
import LeanEval.Ore.Sporadic.LyR3.Final

/-!
# Ore's conjecture for the sporadic group `Ly`

Public entry point: `ore_sporadic_Ly`; the Lyons group `Ly` is shown to have every element a commutator (class-by-class certificate, Sylow/local arguments in `LyR3`). Reference: the ATLAS of Finite Groups.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic in
/-- Ore's conjecture for the sporadic group `Ly`, in its native carrier.

Proved by local covering (`LyR3/`, priority lemma `commutatorSet_eq_univ_of_prio`); the remaining
`sorry`s are the per-stage inputs of `LyR3/Inputs.lean`. -/
theorem ore_sporadic_Ly [Finite (Carrier .Ly)] [IsSimpleGroup (Carrier .Ly)]
    (hnc : ¬ IsMulCommutative (Carrier .Ly)) :
    commutatorSet (Carrier .Ly) = Set.univ :=
  commutatorSet_eq_univ_of_mulEquiv (G := CFSG.Blueprint.NativeSporadic.Ly)
    (H := CFSG.Sporadic.Ly.J) CFSG.Sporadic.Ly.lyEquivJ LyR3.commutatorSet_J

end CFSG.LeanEval.Ore
