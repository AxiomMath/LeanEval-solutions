module

public import CFSG.Blueprint.NativeSporadic
import LeanEval.Ore.Basic
import LeanEval.Ore.Sporadic.HeC.Fin.Main

/-! # Ore's conjecture for He

Every element of the sporadic group He (in its native carrier `Carrier .He`) is a commutator. Route: transport along `heEquivJ` to the matrix group `He.J`, proved in `HeC.Fin.Main` by a class-partition certificate. Reference: ATLAS of Finite Groups; see BLUEPRINT.md (sporadic certificates).
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic in
/-- Ore's conjecture for the sporadic group `He`, in its native carrier. -/
theorem ore_sporadic_He [Finite (Carrier .He)] [IsSimpleGroup (Carrier .He)]
    (hnc : ¬ IsMulCommutative (Carrier .He)) :
    commutatorSet (Carrier .He) = Set.univ :=
  commutatorSet_eq_univ_of_mulEquiv (G := CFSG.Blueprint.NativeSporadic.He)
    (H := CFSG.Sporadic.He.J) CFSG.Sporadic.He.heEquivJ HeC.ore_He_J

end CFSG.LeanEval.Ore
