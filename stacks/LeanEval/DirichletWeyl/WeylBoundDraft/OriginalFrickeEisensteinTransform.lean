module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFrickeEisensteinBoundary
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFrickeChannel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalFrickeEisensteinTransform
open Complex MeasureTheory Set PoincareDomainL2 OriginalChannelProjection PoincareUnfolding
open EisensteinContinuation EisensteinCriticalDomain FrickeEisensteinPairing HyperbolicQuotient
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1)
  (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
  (hs : Function.support φ ⊆ Icc a b)

include hχ in
/-- The actual continued Eisenstein function pairs absolutely with the original compact Poincare vector at every critical parameter. -/
theorem integrable_critical_pair (t : ℝ) :
    IntegrableOn (fun z : UpperHalfPlane => conj (FrickeEisensteinContinuation.value χ (criticalPoint t) z)*
      value χ n φ hφ ha hs z) (gamma0Domain q) := by
  have hu := compact_seed_poincare_unfolding χ n φ
    (fun z : UpperHalfPlane => FrickeEisensteinContinuation.value χ (criticalPoint t) z)
    (FrickeEisensteinPairing.critical_automorphic χ hχ t) hφ
    (continuous_spatial χ (criticalPoint t)) ha hs
  apply hu.1.congr
  filter_upwards [value_ae χ n φ hφ ha hs] with z hz
  rw [hz]
  exact mul_comm _ _

include hχ in
/-- Compact-seed unfolding identifies the analytic pairing with the original quotient-domain integral, with the correct Hermitian conjugation. -/
theorem conj_pair_eq_integral (t : ℝ) :
    conj (pair χ n φ (criticalPoint t)) =
      ∫ z in gamma0Domain q, conj (FrickeEisensteinContinuation.value χ (criticalPoint t) z)*
        value χ n φ hφ ha hs z := by
  have hu := poincare_unfold_cuspStrip χ n φ
    (fun z : UpperHalfPlane => FrickeEisensteinContinuation.value χ (criticalPoint t) z)
    (FrickeEisensteinPairing.critical_automorphic χ hχ t)
    (seedPair_integrable_cuspStrip n φ _ hφ (continuous_spatial χ (criticalPoint t)) ha hs)
  calc
    _ = ∫ z in cuspStrip, seedPair n φ
        (fun z : UpperHalfPlane => FrickeEisensteinContinuation.value χ (criticalPoint t) z) z := by
      unfold pair
      rw [← integral_conj]
      apply integral_congr_ae
      exact ae_of_all _ (fun z => by simp [seedPair])
    _ = ∫ z in gamma0Domain q, PoincareSeries.series χ n φ z*
        conj (FrickeEisensteinContinuation.value χ (criticalPoint t) z) := hu.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [value_ae χ n φ hφ ha hs] with z hz
      rw [hz]
      exact mul_comm _ _

/-- The root's genuine cusp-zero standard transform equals the original-domain E0 pairing. -/
theorem standardTransform_ae :
    OriginalFrickeChannel.standardTransform χ hχ (value χ n φ hφ ha hs) =ᵐ[volume]
      fun t => ∫ z in gamma0Domain q,
        conj (FrickeEisensteinContinuation.value χ (criticalPoint t) z)*value χ n φ hφ ha hs z := by
  have h := OriginalChannelStandardDensity.rescale_ae
    (OriginalFrickeEisensteinBoundary.channelTransform_ae_pair χ hχ n φ hφ ha hs)
  apply h.trans
  apply ae_of_all
  intro t
  dsimp only
  rw [mul_div_cancel₀ t OriginalChannelStandardDensity.two_pi_pos.ne']
  exact conj_pair_eq_integral χ hχ n φ hφ ha hs t

end DirichletWeylBound.OriginalFrickeEisensteinTransform
