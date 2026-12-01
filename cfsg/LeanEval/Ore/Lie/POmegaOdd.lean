module

public import CFSG.Open.StatedDefs
import LeanEval.Ore.Lie.POmegaOdd.Core

/-!
# Ore's conjecture for `PΩ_{2n+1}`

Final assembly for the odd-dimensional orthogonal family `POmegaOdd` (odd characteristic,
`n ≥ 3`), reducing to `POmegaOdd.Core`.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open in
/-- Ore's conjecture for the classical family `POmegaOdd`, in its matrix model. -/
theorem ore_POmegaOdd (n : ℕ) (K : Type) [Field K] [Finite K] (hn : 3 ≤ n) (h2 : (2 : K) ≠ 0)
    [Finite (StatedProj (StatedOmega (StatedQuadOdd n K)))] [IsSimpleGroup (StatedProj (StatedOmega (StatedQuadOdd n K)))] (hnc : ¬ IsMulCommutative (StatedProj (StatedOmega (StatedQuadOdd n K)))) :
    commutatorSet (StatedProj (StatedOmega (StatedQuadOdd n K))) = Set.univ := by
  exact commutatorSet_proj_omegaOdd n K hn h2

end CFSG.LeanEval.Ore
