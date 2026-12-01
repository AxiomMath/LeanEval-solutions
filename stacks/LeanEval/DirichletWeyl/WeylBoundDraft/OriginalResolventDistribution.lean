module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalResolventTests
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalL2Unfolding

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalResolventDistribution
open HyperbolicQuotient CompactQuotientL2 WeightedGradientL2 EffectiveNebentypus
open AutomorphicVariationalResolvent CompactEuclideanGreen
open MeasureTheory CuspidalZeroMode
open scoped ComplexConjugate
variable {q : ℕ}

/-- The exact smooth compact seed obtained by the literal hyperbolic Laplacian. -/
def lapSeed (φ : SmoothSeed) : SmoothSeed :=
  ⟨hypLap φ.val, CompactPoincareLaplacian.support_hypLap φ.property.1,
    CompactPoincareLaplacian.smooth_hypLap φ.property.2⟩

@[simp] theorem value_lapSeed (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)
    (φ : SmoothSeed) : value ρ hρ (lapSeed φ) = lapValue ρ hρ φ := rfl

/-- The full original variational solution satisfies the literal distributional equation
against each genuine compact smooth plane seed. No solution smoothness is assumed. -/
theorem weak_equation (χ : DirichletCharacter ℂ q) (lam : ℝ) (hlam : 0 < lam)
    (f : DomainL2 q) (φ : SmoothSeed) :
    (lam : ℂ) * (∫ z : UpperHalfPlane, φ.val z *
      conj (representative χ (resolvent (character χ) (norm_character χ) lam hlam f) z)) +
    (∫ z : UpperHalfPlane, hypLap φ.val z *
      conj (representative χ (resolvent (character χ) (norm_character χ) lam hlam f) z)) =
    ∫ z : UpperHalfPlane, φ.val z * conj (representative χ f z) := by
  have h := OriginalResolventTests.shifted_test_conj (character χ) (norm_character χ)
    lam hlam f φ
  rw [OriginalL2Unfolding.inner_value, ← value_lapSeed _ _ φ,
    OriginalL2Unfolding.inner_value, OriginalL2Unfolding.inner_value] at h
  exact h

/-- Combined-test form, with every seed/solution pairing integrable. -/
theorem weak_equation_combined (χ : DirichletCharacter ℂ q) (lam : ℝ) (hlam : 0 < lam)
    (f : DomainL2 q) (φ : SmoothSeed) :
    (∫ z : UpperHalfPlane, ((lam : ℂ) * φ.val z + hypLap φ.val z) *
      conj (representative χ (resolvent (character χ) (norm_character χ) lam hlam f) z)) =
    ∫ z : UpperHalfPlane, φ.val z * conj (representative χ f z) := by
  have hφ := OriginalL2Unfolding.seed_pair_integrable χ
    (resolvent (character χ) (norm_character χ) lam hlam f) φ
  have hL := OriginalL2Unfolding.seed_pair_integrable χ
    (resolvent (character χ) (norm_character χ) lam hlam f) (lapSeed φ)
  change Integrable (fun z : UpperHalfPlane => hypLap φ.val z *
    conj (representative χ (resolvent (character χ) (norm_character χ) lam hlam f) z)) at hL
  simp_rw [add_mul, mul_assoc]
  rw [integral_add (hφ.const_mul (lam : ℂ)) hL, integral_const_mul]
  exact weak_equation χ lam hlam f φ

end DirichletWeylBound.OriginalResolventDistribution
