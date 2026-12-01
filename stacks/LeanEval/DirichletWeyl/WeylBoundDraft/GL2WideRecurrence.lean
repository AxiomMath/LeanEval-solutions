module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.GL2WideGamma
open Complex

/-- The reciprocal recurrence holds even at the zeros of reciprocal Gamma. -/
theorem inverse_GammaReal_add_two (s : ℂ) :
    (Gammaℝ s)⁻¹ = (s / 2 / (Real.pi : ℂ)) * (Gammaℝ (s+2))⁻¹ := by
  by_cases hs : s = 0
  · subst s
    simp [Gammaℝ_def, Gamma_zero]
  · rw [Gammaℝ_add_two hs]
    by_cases hg : Gammaℝ s = 0
    · simp [hg]
    · field_simp

end DirichletWeylBound.GL2WideGamma
