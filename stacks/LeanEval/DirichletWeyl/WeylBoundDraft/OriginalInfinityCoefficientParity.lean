module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalHeckeCoefficients
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalReflectionParity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalInfinityCoefficientParity
open MeasureTheory EffectiveNebentypus AutomorphicLaplacian
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

/-- Actual literal-infinity K coefficients inherit original reflection parity at every integer,
including the explicit zero coefficient. -/
theorem coefficient_parity (c : ℂ) (hR : OriginalReflection.operator χ u.val=c • u.val) (n : ℤ) :
    OriginalHeckeCoefficients.coefficient χ u lam he (-n) =
      c * OriginalHeckeCoefficients.coefficient χ u lam he n := by
  by_cases hn : n=0
  · simp only [hn,neg_zero,OriginalHeckeCoefficients.coefficient_zero,mul_zero]
  apply OriginalHeckeCoefficients.coefficient_unique χ u lam he (-n) (neg_ne_zero.mpr hn)
  have hh := OriginalReflectionParity.mode_parity χ c u.val hR n
  filter_upwards [hh,OriginalHeckeCoefficients.coefficient_spec χ u lam he n hn] with y hy hm
  rw [hy,hm]
  simp only [OriginalPoincareBessel.profile,Int.cast_neg,abs_neg]
  ring

end DirichletWeylBound.OriginalInfinityCoefficientParity
