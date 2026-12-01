module

public import LeanEval.Ore.Lie.PSU.RankGauss.Transfer

/-!
# Large-`q` core of `PSU_n(q)`, `n ≥ 4`

For `|K| = q²`, `n ≥ 3` (in particular `n ≥ 4`) and `q ≥ max (2 n) 5`, every element of
`StatedSU n q K` is a commutator of two elements of `StatedSU n q K`, up to a scalar matrix.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open

theorem su_rank_commutator_mod_scalar (n q : ℕ) (K : Type) [Field K] [Finite K]
    (hK : Nat.card K = q ^ 2) (hn : 3 ≤ n) (hq5 : 5 ≤ q) (hq : 2 * n ≤ q)
    (g : GL (Fin n) K) (hg : g ∈ StatedSU n q K) :
    ∃ a ∈ StatedSU n q K, ∃ b ∈ StatedSU n q K, ∃ c ∈ StatedScalars (Fin n) K,
      a * b * a⁻¹ * b⁻¹ = g * c :=
  SUn.su_rank_core q hK hn hq5 hq g hg

end CFSG.LeanEval.Ore
