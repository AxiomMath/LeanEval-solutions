module

public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.ResiduePowerAlgebra

/-- The exact remaining-dimension inverse power is bounded uniformly over dimensions zero to four. -/
theorem inverse_dimension_le {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (n : ℕ) :
    (c⁻¹)^(4-n) ≤ (c⁻¹)^4 := by
  have hi : 1 ≤ c⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hc).mpr
    simpa using hc1
  exact pow_le_pow_right₀ hi (Nat.sub_le 4 n)

/-- The contour separation is chosen before all conductor and weight parameters. -/
theorem exists_separation (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ c < 1/2 ∧ c+ε/2 ≤ ε := by
  refine ⟨min (ε/2) (1/4),lt_min (by linarith) (by norm_num),?_,?_⟩
  · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  · linarith [min_le_left (ε/2) (1/4)]

end DirichletWeylBound.ResiduePowerAlgebra
