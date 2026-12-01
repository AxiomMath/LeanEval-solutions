module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeEisensteinContinuation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeEisensteinIndexOne
open Complex EisensteinCriticalDomain
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- No Gauss factor occurs in the actual index-one scalar. -/
lemma extension_one (y : ℝ) (s : ℂ) :
    FrickeEisensteinCoefficient.extension χ 1 y s=
      FrickeEisensteinCoefficient.prefactor χ s*(Real.sqrt y:ℂ)*BesselK.K (s-1/2) (2*Real.pi*y) := by
  simp [FrickeEisensteinCoefficient.extension,FrickeRamanujanSeries.divisorPolynomial_one]

/-- The actual index-one Fourier coefficient and its nonzero critical-line normalization. -/
theorem coefficient_one (hχ : χ^2≠1) (y : ℝ) (hy : 0<y) (t : ℝ) :
    FrickeEisensteinContinuation.coefficient χ 1 y hy (criticalPoint t)=
      FrickeEisensteinCoefficient.prefactor χ (criticalPoint t)*(Real.sqrt y:ℂ)*
        BesselK.K (criticalPoint t-1/2) (2*Real.pi*y) ∧
      FrickeEisensteinCoefficient.prefactor χ (criticalPoint t)≠0 := by
  constructor
  · rw [FrickeEisensteinContinuation.eq_critical χ hχ (by norm_num),extension_one]
  · exact FrickeEisensteinCoefficient.prefactor_critical_ne_zero χ t
      (FrickeEisensteinContinuation.inverse_nonquadratic χ hχ)

end DirichletWeylBound.FrickeEisensteinIndexOne
