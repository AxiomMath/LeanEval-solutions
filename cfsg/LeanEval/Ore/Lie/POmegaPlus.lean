module

public import CFSG.Open.StatedDefs
import LeanEval.Ore.Lie.POmegaPlus.LargeField
import LeanEval.Ore.Lie.POmegaPlus.SmallField

/-!
# Ore's conjecture for `PΩ⁺_{2n}`

Final assembly for the plus-type even-dimensional orthogonal family, `n ≥ 4`: large fields via
Ellers–Gordeev with a regular split torus element (`POmegaPlus.LargeField`), small fields via
explicit computation (`POmegaPlus.SmallField`).
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open in
/-- Ore's conjecture for the classical family `POmegaPlus`, in its matrix model. -/
theorem ore_POmegaPlus (n : ℕ) (hn4 : 4 ≤ n) (K : Type) [Field K] [Finite K]
    [Finite (StatedProj (StatedOmega (StatedQuadPlus n K)))] [IsSimpleGroup (StatedProj (StatedOmega (StatedQuadPlus n K)))] (hnc : ¬ IsMulCommutative (StatedProj (StatedOmega (StatedQuadPlus n K)))) :
    commutatorSet (StatedProj (StatedOmega (StatedQuadPlus n K))) = Set.univ := by
  by_cases hq : 2 * n + 1 ≤ Nat.card K
  · exact ore_POmegaPlus_LargeField n K hq hnc
  · exact ore_POmegaPlus_SmallField n hn4 K (by omega) hnc

end CFSG.LeanEval.Ore
