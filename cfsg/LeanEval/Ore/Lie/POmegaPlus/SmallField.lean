module

public import CFSG.Open.StatedDefs
public import LeanEval.Ore.Lie.POmegaPlus.SiegelEven
public import LeanEval.Ore.Lie.POmegaPlus.SiegelSpin

/-!
# `PΩ⁺_{2n}(K)`, small fields

`ore_POmegaPlus_SmallField`: Ore's conjecture for small fields via the Siegel route (`SiegelEven`, in odd characteristic using the spinor-norm property of the big cell `sqCell_odd` from `SiegelSpin`).
-/

public section

namespace CFSG.LeanEval.Ore

/-- **Spinor-norm property of the big cell, odd characteristic** (`SQCell`), from `SiegelSpin.lean`. -/
theorem sqCell_odd (n : ℕ) (hn : 3 ≤ n) (K : Type) [Field K] [Finite K] (hK : ringChar K ≠ 2) :
    SQCell n K := by
  letI : Invertible (2 : K) := invertibleOfNonzero (Ring.two_ne_zero hK)
  exact sqCell_of_odd hn

open CFSG.Open in
/-- Ore for `PΩ⁺_{2n}(K)`, small field: the Siegel route (`SiegelEven.lean`, inputs `siegel_R3a_gen`
and, for odd characteristic, `sqCell_odd`). -/
theorem ore_POmegaPlus_SmallField (n : ℕ) (hn : 4 ≤ n) (K : Type) [Field K] [Finite K]
    (hq : Nat.card K ≤ 2 * n)
    [Finite (StatedProj (StatedOmega (StatedQuadPlus n K)))] [IsSimpleGroup (StatedProj (StatedOmega (StatedQuadPlus n K)))] (hnc : ¬ IsMulCommutative (StatedProj (StatedOmega (StatedQuadPlus n K)))) :
    commutatorSet (StatedProj (StatedOmega (StatedQuadPlus n K))) = Set.univ := by
  by_cases h : ringChar K = 2
  · haveI : CharP K 2 := ringChar.of_eq h
    exact ore_POmegaPlus_even n hn K
  · exact ore_POmegaPlus_of_SQ n hn K (sqCell_odd n (by omega) K h)

end CFSG.LeanEval.Ore
