module

public import CFSG.Open.StatedDefs
public import LeanEval.Ore.Lie.PSU.ProjScalar
public import LeanEval.Ore.Lie.PSU.Small2.Final2

/-!
# Ore for `PSU_n(q)`, `n ≥ 4`: small `q` (relative to `n`)

Complements the large-`q` Levi induction of `PSU/RankGauss/*` (valid for `2 n ≤ q`, see
`su_rank_commutator_mod_scalar`).  Here `q < 2 n`.  Proved from `Small2/Final2.lean`
(`ore_PSU_small_modScalar`), which depends on the pieces listed in `tasks/psu-small.md`.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open in
/-- Ore's conjecture for `PSU_n(q)` with `n ≥ 4` and `q < 2n`: every element of the projective special unitary group over `𝔽_{q²}` is a commutator. -/
theorem ore_PSU_smallField (n q : ℕ) (K : Type) [Field K] [Finite K] (hK : Nat.card K = q ^ 2)
    (hn : 4 ≤ n) (hq : q < 2 * n)
    [Finite (StatedProj (StatedSU n q K))] [IsSimpleGroup (StatedProj (StatedSU n q K))]
    (hnc : ¬ IsMulCommutative (StatedProj (StatedSU n q K))) :
    commutatorSet (StatedProj (StatedSU n q K)) = Set.univ :=
  commutatorSet_proj_of_mod_scalar n q K fun g hg =>
    SUn.Cell.ore_PSU_small_modScalar n q K hK hn hq g hg

end CFSG.LeanEval.Ore
