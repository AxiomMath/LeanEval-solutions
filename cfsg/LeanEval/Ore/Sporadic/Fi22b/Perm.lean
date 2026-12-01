module

public import LeanEval.Ore.Sporadic.Fi22b.Classes

/-!
# Ore's conjecture for `Fi22` in its permutation model

`ore_fi22P`: every element of the 3510-point permutation group `fi22P` is a commutator, obtained
from the class partition `Fi22.ore_fi22P_of_sub`.  Reference: ATLAS, p. 163.
-/

public section

namespace CFSG.LeanEval.Ore

/-- Ore's conjecture for `Fi22` in its 3510-point permutation model (`|fi22P| = 64561751654400`,
2-transitive on 3510 points...).  Proved by the class partition (`Fi22.ore_fi22P_of_sub`). -/
theorem ore_fi22P : commutatorSet CFSG.Monster.B.Fischer.fi22P = Set.univ :=
  Fi22.ore_fi22P_of_sub

end CFSG.LeanEval.Ore
