module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPoincareEisensteinBoundary

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalPoincareEisensteinTransform
open Complex MeasureTheory Set PoincareDomainL2 OriginalChannelProjection PoincareUnfolding
open EisensteinContinuation EisensteinCriticalDomain ContinuedEisensteinCompact HyperbolicQuotient
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1)
  (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
  (hs : Function.support φ ⊆ Icc a b)

include hχ in
/-- The actual continued Eisenstein function pairs absolutely with the original compact Poincare vector at every critical parameter. -/
theorem integrable_critical_pair (t : ℝ) :
    IntegrableOn (fun z : UpperHalfPlane => conj (continuedE χ (criticalPoint t) (z.re,z.im))*
      value χ n φ hφ ha hs z) (gamma0Domain q) := by
  have hu := compact_seed_poincare_unfolding χ n φ
    (fun z : UpperHalfPlane => continuedE χ (criticalPoint t) (z.re,z.im))
    (EisensteinCriticalLine.critical_automorphy χ t (Or.inr hχ)) hφ
    (continuous_spatial χ (criticalPoint t)) ha hs
  apply hu.1.congr
  filter_upwards [value_ae χ n φ hφ ha hs] with z hz
  rw [hz]
  exact mul_comm _ _

include hχ in
/-- Compact-seed unfolding identifies the analytic pairing with the original quotient-domain integral, with the correct Hermitian conjugation. -/
theorem conj_pair_eq_integral (t : ℝ) :
    conj (pair χ n φ (criticalPoint t)) =
      ∫ z in gamma0Domain q, conj (continuedE χ (criticalPoint t) (z.re,z.im))*
        value χ n φ hφ ha hs z := by
  have hu := poincare_unfold_cuspStrip χ n φ
    (fun z : UpperHalfPlane => continuedE χ (criticalPoint t) (z.re,z.im))
    (EisensteinCriticalLine.critical_automorphy χ t (Or.inr hχ))
    (seedPair_integrable_cuspStrip n φ _ hφ (continuous_spatial χ (criticalPoint t)) ha hs)
  calc
    _ = ∫ z in cuspStrip, seedPair n φ
        (fun z : UpperHalfPlane => continuedE χ (criticalPoint t) (z.re,z.im)) z := by
      unfold pair
      rw [← integral_conj]
      apply integral_congr_ae
      exact ae_of_all _ (fun z => by simp [seedPair])
    _ = ∫ z in gamma0Domain q, PoincareSeries.series χ n φ z*
        conj (continuedE χ (criticalPoint t) (z.re,z.im)) := hu.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [value_ae χ n φ hφ ha hs] with z hz
      rw [hz]
      exact mul_comm _ _

/-- The actual channel Fourier coefficients of every original compact positive-height Poincare vector are the genuine continued Eisenstein coefficients. -/
theorem channelTransform_ae :
    (channelTransform χ hχ (value χ n φ hφ ha hs) : ℝ → ℂ) =ᵐ[volume]
      fun t => ∫ z in gamma0Domain q,
        conj (continuedE χ (1/2+2*Real.pi*I*(t:ℂ)) (z.re,z.im))*value χ n φ hφ ha hs z := by
  apply (OriginalPoincareEisensteinBoundary.channelTransform_ae_pair χ hχ n φ hφ ha hs).trans
  apply ae_of_all
  intro t
  have he : criticalPoint (2*Real.pi*t)=1/2+2*Real.pi*I*(t:ℂ) := by
    unfold criticalPoint
    push_cast
    ring
  simpa only [he] using conj_pair_eq_integral χ hχ n φ hφ ha hs (2*Real.pi*t)

end DirichletWeylBound.OriginalPoincareEisensteinTransform
