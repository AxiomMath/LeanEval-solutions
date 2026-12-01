module

public import LeanEval.Ore.Lie.POmegaOdd.Exist
public import LeanEval.Ore.Lie.POmegaOdd.Induction

/-!
# The Gauss step for `Ω_{2n+1}(K)` (from `Induction.lean`; open sub-lemmas in `Skeleton.lean`)
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

/-- **Gauss step (open).** For `K` finite of odd characteristic and `|K| ≥ 4n+3`, every
`g ∈ Ω_{2n+1}(K)` is conjugate under the full isometry group into `U⁻ · U` (lower times upper), where `U` (resp. `U⁻`)
is the group of isometries that are unit upper (resp. lower) triangular in the basis ordered
`e₁,…,eₙ,z,fₙ,…,f₁`.  Equivalently, in a suitable hyperbolic frame the leading principal minors
`1 ≤ k ≤ n` of `g` all equal `1` (the minors for `k > n` then follow, as `g = σ(g)⁻¹`).

NB. This is arithmetic, not just linear algebra: `U⁻U ⊆ Ω`, so `g ∈ SO ∖ Ω` must fail. -/
theorem gauss_omegaOdd (n : ℕ) (K : Type) [Field K] [Finite K] (hn : 3 ≤ n)
    (h2 : (2 : K) ≠ 0) (hq : 4 * n + 3 ≤ Nat.card K) :
    ∀ g ∈ StatedOmega (StatedQuadOdd n K), ∃ k ∈ IsoGrp (StatedQuadOdd n K),
      ∃ u ∈ unipOdd (K := K) (fun a => - posOdd n a)
        (fun a b hab => posOdd_injective n (neg_injective hab)),
      ∃ v ∈ unipOdd (K := K) (posOdd n) (posOdd_injective n),
      k * g * k⁻¹ = u * v :=
  fun g hg => gauss_induction h2 n (by omega) g (omega_le_spinKer h2 n hg)

end CFSG.LeanEval.Ore
