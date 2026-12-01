module

import LeanEval.Ore.Lie.PSU.Three
import LeanEval.Ore.Lie.PSU.Rank
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import CFSG.Open.StatedDefs

/-!
# Ore's conjecture for `PSU`

Final assembly for `PSU_n(q)` over `𝔽_{q²}`: dimension three is `PSU.Three`, dimension `≥ 4` is
`PSU.Rank` (the hypothesis is `3 ≤ n`).
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open in
/-- Ore's conjecture for the classical family `PSU`, in its matrix model. -/
theorem ore_PSU (n q : ℕ) (K : Type) [Field K] [Finite K]
    (hK : Nat.card K = q ^ 2) (h3 : 3 ≤ n)
    [Finite (StatedProj (StatedSU n q K))] [IsSimpleGroup (StatedProj (StatedSU n q K))]
    (hnc : ¬ IsMulCommutative (StatedProj (StatedSU n q K))) :
    commutatorSet (StatedProj (StatedSU n q K)) = Set.univ := by
  rcases (show n = 3 ∨ 4 ≤ n by omega) with hn | hn
  · exact ore_PSU_three n q K hK hn hnc
  · exact ore_PSU_rank n q K hK hn hnc

end CFSG.LeanEval.Ore
