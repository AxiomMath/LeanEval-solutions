module

public import CFSG.Sporadic.Schreier.Co3Order
public import LeanEval.Ore.Sporadic.Co3.Classes

/-! # Co₃ in its 276-point permutation model

States Ore's conjecture for the 2-transitive permutation model `co3P` of Co₃ (ATLAS p. 134), proved from the class partition of `Co3.Classes`.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Sporadic.Schreier.Co3

/-- Ore's conjecture for `Co3` in its 276-point permutation model (`|co3P| = 495766656000`,
2-transitive).  Proved by the class partition (`Co3.ore_co3P_of_sub`). -/
theorem ore_co3P : commutatorSet co3P = Set.univ := by
  exact Co3.ore_co3P_of_sub

end CFSG.LeanEval.Ore
