module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalResolventCuspDistribution
public import LeanEval.DirichletWeyl.WeylBoundDraft.AutomorphicLaplacian

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalEigenDistribution
open Complex UpperHalfPlane MeasureTheory WeightedGradientL2 CompactQuotientL2
open CuspidalZeroMode EffectiveNebentypus AutomorphicLaplacian AutomorphicClosedForm
open CompactEuclideanGreen CuspScaling TransportedSmoothSeed
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Original closed-domain eigenvectors satisfy the seed identity without any regularity premise. -/
theorem seed_inner (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u = (lam : ℂ) • u.val)
    (φ : SmoothSeed) :
    inner ℂ u.val (lapValue (character χ) (norm_character χ) φ) =
      (lam : ℂ) * inner ℂ u.val (value (character χ) (norm_character χ) φ) := by
  have h := form_identity (character χ) (norm_character χ) u
    (testInclusion (character χ) (norm_character χ)
      (AutomorphicDirichletForm.ofSeed (character χ) (norm_character χ) φ))
  rw [OriginalResolventTests.green_test_right, inclusion_lift, he, inner_smul_right] at h
  change inner ℂ (lapValue (character χ) (norm_character χ) φ) u.val =
    (lam : ℂ) * inner ℂ (value (character χ) (norm_character χ) φ) u.val at h
  have hh := congrArg conj h
  simpa only [map_mul, inner_conj_symm, Complex.conj_ofReal] using hh

/-- Genuine distributional eigen-equation against every compact smooth plane seed. -/
theorem weak_equation (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u = (lam : ℂ) • u.val)
    (φ : SmoothSeed) :
    (∫ z : ℍ, hypLap φ.val z * conj (representative χ u.val z)) =
      (lam : ℂ) * ∫ z : ℍ, φ.val z * conj (representative χ u.val z) := by
  have h := seed_inner χ u lam he φ
  rw [← OriginalResolventDistribution.value_lapSeed _ _ φ,
    OriginalL2Unfolding.inner_value, OriginalL2Unfolding.inner_value] at h
  exact h

/-- The ORIGINAL eigen-equation in the literal width-normalized cusp chart. -/
theorem cusp_weak_equation (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u = (lam : ℂ) • u.val)
    (σ : KloostermanCosets.SL2) (φ : SmoothSeed) :
    (∫ z : ℍ, hypLap φ.val z * conj (representative χ u.val (scaling q σ • z))) =
      (lam : ℂ) * ∫ z : ℍ, φ.val z * conj (representative χ u.val (scaling q σ • z)) := by
  have h := weak_equation χ u lam he
    (seed (scaling q σ)⁻¹ (OriginalResolventCuspDistribution.scaling_inv_pos σ) φ)
  simpa only [starRingEnd_apply, pair_integral, lap_pair_integral, inv_inv] using h

end DirichletWeylBound.OriginalEigenDistribution
