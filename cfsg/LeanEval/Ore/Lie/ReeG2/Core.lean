module

public import LeanEval.Ore.Lie.ReeG2.Main

/-!
# Ore's conjecture for the Ree-type group `Γ = ²G₂(K)`

Combines the Borel case (`borel_mem`) and the non-Borel Bruhat case (`nonBorel_mem`) of
`ReeG2.Main` into `ore_reeGamma`: every element of `Γ` is a commutator when `|K| = 3^(2a+1)`, `a ≥ 1`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Ree

variable {a : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.G2.prime]

/-- Ore for `Γ = ²G₂(K)`, `|K| = 3^(2a+1)`, `a ≥ 1`. -/
theorem ore_reeGamma (ha : 1 ≤ a) (hK : Nat.card K = 3 ^ (2 * a + 1)) :
    commutatorSet (ReeTag.G2.reeGamma K a) = Set.univ := by
  refine Set.eq_univ_of_forall fun g => ?_
  by_cases hg : g ∈ Bg a K
  · exact borel_mem hK ha hg
  · exact nonBorel_mem hK ha hg

end CFSG.LeanEval.Ore
