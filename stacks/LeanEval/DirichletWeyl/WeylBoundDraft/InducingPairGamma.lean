module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2AFEWeight

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.InducingPairGamma

variable {q : ℕ}

/-- Even inducing parity leaves the original twisting Gamma factor unchanged. -/
theorem even_iff (χ μ : DirichletCharacter ℂ q) (hμ : μ.Even) :
    (χ * μ⁻¹).Even ↔ χ.Even := by
  change (χ * μ⁻¹) (-1) = 1 ↔ χ (-1) = 1
  rw [MulChar.mul_apply, MulChar.inv_apply_eq_inv']
  change μ (-1) = 1 at hμ
  rw [hμ, inv_one, mul_one]

theorem gammaFactor_eq (χ μ : DirichletCharacter ℂ q) (hμ : μ.Even) (s : ℂ) :
    (χ * μ⁻¹).gammaFactor s = χ.gammaFactor s := by
  unfold DirichletCharacter.gammaFactor
  rw [even_iff χ μ hμ]

theorem pairRatio_eq (χ μ : DirichletCharacter ℂ q) (hμ : μ.Even) (t : ℝ) (z : ℂ) :
    GL2AFEWeight.pairRatio (χ * μ⁻¹) t z = GL2AFEWeight.pairRatio χ t z := by
  simp only [GL2AFEWeight.pairRatio, gammaFactor_eq χ μ hμ]

theorem weight_eq (χ μ : DirichletCharacter ℂ q) (hμ : μ.Even) (j : ℕ) (t y : ℝ) :
    GL2AFEWeight.weight (χ * μ⁻¹) j t y = GL2AFEWeight.weight χ j t y := by
  have he : GL2AFEWeight.integrand (χ * μ⁻¹) j t y =
      GL2AFEWeight.integrand χ j t y := by
    funext z
    simp only [GL2AFEWeight.integrand, pairRatio_eq χ μ hμ]
  unfold GL2AFEWeight.weight
  rw [he]

end DirichletWeylBound.InducingPairGamma
