module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalResolventDistribution
public import LeanEval.DirichletWeyl.WeylBoundDraft.TransportedSmoothSeed

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalResolventCuspDistribution
open Complex UpperHalfPlane MeasureTheory WeightedGradientL2 CompactQuotientL2
open CuspidalZeroMode EffectiveNebentypus AutomorphicVariationalResolvent
open CompactEuclideanGreen CuspScaling TransportedSmoothSeed
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q]

/-- Positivity of the actual inverse normalized cusp matrix. -/
theorem scaling_inv_pos (σ : KloostermanCosets.SL2) :
    0 < ((scaling q σ)⁻¹).val.det := by
  change 0 < (((scaling q σ)⁻¹).det : ℝ)
  simp [scaling_det]

/-- Every genuine pulled-back quotient representative pairs integrably with each compact seed. -/
theorem seed_pair_integrable (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (σ : KloostermanCosets.SL2) (φ : SmoothSeed) :
    Integrable (fun z : ℍ => φ.val z * conj (representative χ f (scaling q σ • z))) := by
  have hi := OriginalL2Unfolding.seed_pair_integrable χ f
    (seed (scaling q σ)⁻¹ (scaling_inv_pos σ) φ)
  have ht := (measurePreserving_smul (scaling q σ) (volume : Measure ℍ)).integrable_comp_of_integrable hi
  simpa only [Function.comp_def, seed_coe, inv_smul_smul] using ht

/-- The ORIGINAL full resolvent satisfies the literal weak equation in every genuine
width-normalized rational cusp coordinate. No smoothness of the solution is assumed. -/
theorem weak_equation (χ : DirichletCharacter ℂ q) (lam : ℝ) (hlam : 0 < lam)
    (f : DomainL2 q) (σ : KloostermanCosets.SL2) (φ : SmoothSeed) :
    (lam : ℂ) * (∫ z : ℍ, φ.val z * conj
      (representative χ (resolvent (character χ) (norm_character χ) lam hlam f)
        (scaling q σ • z))) +
    (∫ z : ℍ, hypLap φ.val z * conj
      (representative χ (resolvent (character χ) (norm_character χ) lam hlam f)
        (scaling q σ • z))) =
    ∫ z : ℍ, φ.val z * conj (representative χ f (scaling q σ • z)) := by
  have h := OriginalResolventDistribution.weak_equation χ lam hlam f
    (seed (scaling q σ)⁻¹ (scaling_inv_pos σ) φ)
  simp only [starRingEnd_apply, pair_integral, lap_pair_integral, inv_inv] at h
  exact h

end DirichletWeylBound.OriginalResolventCuspDistribution
