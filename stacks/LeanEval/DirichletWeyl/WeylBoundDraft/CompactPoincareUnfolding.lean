module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactPoincareSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactPoincareUnfolding
open HyperbolicQuotient CompactPoincareSeries MeasureTheory
open scoped ENNReal ComplexConjugate

/-- Absolute convergence of full-group periodization follows from the true fundamental domain. -/
theorem periodization_integrable (q : ℕ) {f : UpperHalfPlane → ℂ} (hf : Integrable f) :
    IntegrableOn (fun z => ∑' g : effectiveGamma0 q, f (g • z)) (gamma0Domain q) := by
  have hi (g : effectiveGamma0 q) : IntegrableOn (fun z => f (g • z)) (gamma0Domain q) :=
    ((measurePreserving_smul g volume).integrable_comp_of_integrable hf).integrableOn
  refine ⟨AEStronglyMeasurable.tsum (fun g => (hi g).aestronglyMeasurable), ?_⟩
  apply lt_of_le_of_lt (lintegral_mono (fun z => enorm_tsum_le_tsum_enorm))
  rw [lintegral_tsum (fun g => (hi g).aestronglyMeasurable.enorm),
    ← (gamma0Domain_fundamental q).lintegral_eq_tsum'' (fun z => ‖f z‖ₑ)]
  exact hf.hasFiniteIntegral

/-- Exact full-group unfolding, justified by absolute sum-integral convergence. -/
theorem integral_periodization (q : ℕ) {f : UpperHalfPlane → ℂ} (hf : Integrable f) :
    (∫ z in gamma0Domain q, ∑' g : effectiveGamma0 q, f (g • z)) = ∫ z, f z := by
  rw [integral_tsum]
  · exact ((gamma0Domain_fundamental q).integral_eq_tsum'' f hf).symm
  · intro g
    exact ((measurePreserving_smul g volume).integrable_comp_of_integrable hf).integrableOn.aestronglyMeasurable
  · rw [← (gamma0Domain_fundamental q).lintegral_eq_tsum'' (fun z => ‖f z‖ₑ)]
    exact hf.hasFiniteIntegral.ne

/-- Compactness is only asserted for the original seed, before periodization. -/
theorem compact_seed_pair {φ : ℂ → ℂ} (hs : SeedSupport φ) (F : UpperHalfPlane → ℂ) :
    HasCompactSupport (fun z : UpperHalfPlane => φ z * conj (F z)) := by
  apply HasCompactSupport.of_support_subset_isCompact (compact_target hs)
  intro z hz
  exact subset_tsupport φ (by intro h; exact hz (by simp [h]))

theorem integrable_seed_pair {φ : ℂ → ℂ} (hs : SeedSupport φ) (hφ : Continuous φ)
    {F : UpperHalfPlane → ℂ} (hF : Continuous F) :
    Integrable (fun z : UpperHalfPlane => φ z * conj (F z)) :=
  ((hφ.comp UpperHalfPlane.continuous_coe).mul hF.star).integrable_of_hasCompactSupport
    (compact_seed_pair hs F)

/-- A literal compact seed against a genuine automorphic continuous function. -/
theorem compact_unfold (q : ℕ) {φ : ℂ → ℂ} (hs : SeedSupport φ) (hφ : Continuous φ)
    {F : UpperHalfPlane → ℂ} (hFc : Continuous F)
    (hF : ∀ g : effectiveGamma0 q, ∀ z, F (g • z) = F z) :
    IntegrableOn (fun z => series q φ z * conj (F z)) (gamma0Domain q) ∧
    (∫ z in gamma0Domain q, series q φ z * conj (F z)) =
      ∫ z : UpperHalfPlane, φ z * conj (F z) := by
  have hi := integrable_seed_pair hs hφ hFc
  have he : (fun z => series q φ z * conj (F z)) =
      (fun z => ∑' g : effectiveGamma0 q, φ (g • z : UpperHalfPlane) * conj (F (g • z))) := by
    funext z
    simp_rw [hF]
    exact (tsum_mul_right).symm
  rw [he]
  exact ⟨periodization_integrable q hi, integral_periodization q hi⟩

/-- In particular the two actual compact-seed Poincaré series have a convergent quotient pairing. -/
theorem compact_pair_unfold (q : ℕ) {φ ψ : ℂ → ℂ}
    (hφs : SeedSupport φ) (hψs : SeedSupport ψ) (hφ : Continuous φ) (hψ : Continuous ψ) :
    IntegrableOn (fun z => series q φ z * conj (series q ψ z)) (gamma0Domain q) ∧
    (∫ z in gamma0Domain q, series q φ z * conj (series q ψ z)) =
      ∫ z : UpperHalfPlane, φ z * conj (series q ψ z) :=
  compact_unfold q hφs hφ (continuous_series q hψs hψ) (series_smul q ψ)

end DirichletWeylBound.CompactPoincareUnfolding
