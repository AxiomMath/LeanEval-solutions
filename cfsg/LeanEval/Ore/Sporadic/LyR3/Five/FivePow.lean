module

public import LeanEval.Ore.Sporadic.Criteria
public import CFSG.RankThree.PartOne.KS.LyFiveCore
public import LeanEval.Ore.Sporadic.LyR3.Five.F5Agg

/-!
# Ly 5A part (b): every element of `J` of `5`-power order is a commutator

Sylow-5 subgroup of `K = G2(5)` (15625 elements `Φ k = r0^a0 ⋯ r5^a5`, which is a Sylow-5 subgroup of `J`),
each `Φ k` is `[τ_i, Φ w]` for one of 38 elements `τ_i` of `K` (kernel-checked in the chunked files `F5*`).
-/

public section

namespace CFSG.LeanEval.Ore.LyR3

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier

theorem five_pow_comm : ∀ g : J, (∃ e : ℕ, orderOf g = 5 ^ e) → g ∈ commutatorSet J :=
  F5.five_pow_comm_J

end CFSG.LeanEval.Ore.LyR3
