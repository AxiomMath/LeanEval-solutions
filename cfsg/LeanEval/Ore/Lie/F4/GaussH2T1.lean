module

public import LeanEval.Ore.Lie.F4.GaussH2Defs
public import CFSG.LieType.Chevalley.RankOneCentralImage
public import CFSG.LieType.Chevalley.GraphFixedD4TorusWords
public import CFSG.LocalAnalysis.ComponentInitial.RootDiagonalConjugation

/-!
# H2′ base case: a torus element commuting with every simple `x_j` is trivial.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

variable {τ : Tag} {K : Type} [Field K]

/-- Worker task: write `T = rootDiagUnit τ a` (`exists_rootDiagUnit_eq_of_mem_torusGroup`);
by `root_diagonal_conjugation`, `T x_j(c) T⁻¹ = x_j(a_j c)`; commuting forces `a_j c = c`
(`xUnit` injective: `exceptional_ordinary_rank_one_central_image`), so `a_j = 1`, `T = 1`
(`rootDiag_one`). -/
theorem torus_eq_one_of_commute {T : ModGL τ K} (hT : T ∈ torusGroup τ K)
    (h : ∀ (j : Fin τ.rank) (x : K), T⁻¹ * xUnit τ K j x * T⁻¹⁻¹ = xUnit τ K j x) : T = 1 := by
  obtain ⟨a, rfl⟩ := exists_rootDiagUnit_eq_of_mem_torusGroup hT
  have hone : a = 1 := by
    funext j
    have h1 := h j 1
    have h2 : rootDiagUnit τ a * xUnit τ K j 1 * (rootDiagUnit τ a)⁻¹ = xUnit τ K j 1 := by
      have h3 : xUnit τ K j 1 * rootDiagUnit τ a = rootDiagUnit τ a * xUnit τ K j 1 := by
        rw [inv_inv, mul_assoc, inv_mul_eq_iff_eq_mul] at h1
        exact h1
      rw [← h3, mul_assoc, mul_inv_cancel, mul_one]
    rw [(root_diagonal_conjugation τ K a).1 j 1, mul_one] at h2
    have := (exceptional_ordinary_rank_one_central_image (K := K) τ j).choose_spec.2.2.2.2.2.2.1 h2
    exact Units.ext this
  subst hone
  ext1
  exact rootDiag_one

end CFSG.LeanEval.Ore.Chev
