module

public import CFSG.Open.StatedDefs
public import LeanEval.Ore.Lie.PSU.RankGaussCore
public import LeanEval.Ore.Lie.PSU.ProjScalar
public import LeanEval.Ore.Lie.PSU.RankSmall

/-!
# Ore for `PSU_n(q)`, `n ≥ 4`

Combines the large-field Gauss argument (`PSU.RankGaussCore`) with the small-field cases
(`PSU.RankSmall`) and the projective scalar bookkeeping (`PSU.ProjScalar`).
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open

/-- Ore's conjecture for `PSU_n(q)` with `n ≥ 4`: every element of the projective special unitary group over `𝔽_{q²}` is a commutator, combining the large-field and small-field cases. -/
theorem ore_PSU_rank (n q : ℕ) (K : Type) [Field K] [Finite K] (hK : Nat.card K = q ^ 2) (hn : 4 ≤ n)
    [Finite (StatedProj (StatedSU n q K))] [IsSimpleGroup (StatedProj (StatedSU n q K))] (hnc : ¬ IsMulCommutative (StatedProj (StatedSU n q K))) :
    commutatorSet (StatedProj (StatedSU n q K)) = Set.univ := by
  by_cases hq : 2 * n ≤ q
  · exact commutatorSet_proj_of_mod_scalar n q K fun g hg =>
      su_rank_commutator_mod_scalar n q K hK (by omega) (by omega) hq g hg
  · exact ore_PSU_smallField n q K hK hn (by omega) hnc

end CFSG.LeanEval.Ore
