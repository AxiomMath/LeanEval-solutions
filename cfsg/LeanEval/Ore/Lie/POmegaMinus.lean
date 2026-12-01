module

public import CFSG.Open.StatedDefs
import LeanEval.Ore.Lie.POmegaMinus.LargeField
import LeanEval.Ore.Lie.POmegaMinus.SmallField

/-!
# Ore's conjecture for `PΩ⁻_{2n}`

Final assembly for the minus-type even-dimensional orthogonal family, `n ≥ 4`: large fields
(`POmegaMinus.LargeField`) and small fields (`POmegaMinus.SmallField`).
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open in
/-- Ore's conjecture for the classical family `POmegaMinus`, in its matrix model. -/
theorem ore_POmegaMinus (n : ℕ) (hn : 4 ≤ n) (K : Type) [Field K] [Finite K] (b c : K)
    (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    [Finite (StatedProj (StatedOmega (StatedQuadMinus n K b c)))] [IsSimpleGroup (StatedProj (StatedOmega (StatedQuadMinus n K b c)))] (hnc : ¬ IsMulCommutative (StatedProj (StatedOmega (StatedQuadMinus n K b c)))) :
    commutatorSet (StatedProj (StatedOmega (StatedQuadMinus n K b c))) = Set.univ := by
  rcases lt_or_ge (Nat.card K) (4 * n) with h | h
  · exact ore_POmegaMinus_smallField n hn K b c hbc h hnc
  · exact ore_POmegaMinus_largeField n hn K b c hbc h hnc

end CFSG.LeanEval.Ore
