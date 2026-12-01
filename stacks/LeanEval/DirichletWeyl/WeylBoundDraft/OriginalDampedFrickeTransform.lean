module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFrickePoincareSupport
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeEisensteinContinuation
public import LeanEval.DirichletWeyl.WeylBoundDraft.HalfLineFourierBoundary
public import LeanEval.DirichletWeyl.WeylBoundDraft.L2FourierIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalDampedFrickeTransform
open Complex MeasureTheory Filter Set CompactQuotientL2 OriginalChannelProjection
open PoincareDomainL2 HalfLineL2Damping
open scoped Topology FourierTransform
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1)
  (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a)
  (hs : Function.support φ ⊆ Icc a b)

/-- The actual exponentially damped logarithmic restriction of the original Poincare vector. -/
def damped (σ : ℝ) (hσ : 0 ≤ σ) : HalfLineL2Damping.H :=
  operator (Real.log (1/((q:ℝ)*a))) σ hσ
    (restriction (χ⁻¹) (FrickeEisensteinContinuation.inverse_nonquadratic χ hχ)
      (OriginalFricke.operator χ (value χ n φ hφ ha hs)))

lemma integrable_damped (σ : ℝ) (hσ : 0 < σ) :
    Integrable (damped χ hχ n φ hφ ha hs σ hσ.le : ℝ → ℂ) volume :=
  HalfLineL2Damping.operator_integrable _ σ hσ _
    (OriginalFrickePoincareSupport.restriction_upper_support χ n φ hφ ha hs
      (FrickeEisensteinRows.level_ne_one χ hχ) (FrickeEisensteinContinuation.inverse_nonquadratic χ hχ))

/-- Actual L² coefficients equal the ordinary absolutely convergent Fourier integral after damping. -/
theorem ordinary_fourier_ae (σ : ℝ) (hσ : 0 < σ) :
    ((𝓕 (damped χ hχ n φ hφ ha hs σ hσ.le) : HalfLineL2Damping.H) : ℝ → ℂ) =ᵐ[volume]
      𝓕 (fun r : ℝ => (Real.exp (σ * (r-Real.log (1/((q:ℝ)*a)))) : ℂ) *
        restriction (χ⁻¹) (FrickeEisensteinContinuation.inverse_nonquadratic χ hχ)
      (OriginalFricke.operator χ (value χ n φ hφ ha hs)) r) := by
  apply (L2FourierIntegral.fourier_ae _ (integrable_damped χ hχ n φ hφ ha hs σ hσ)).trans
  exact ae_of_all volume (fun t => Real.fourier_congr_ae
    (operator_exponential_ae _ σ hσ.le _
      (OriginalFrickePoincareSupport.restriction_upper_support χ n φ hφ ha hs
      (FrickeEisensteinRows.level_ne_one χ hχ) (FrickeEisensteinContinuation.inverse_nonquadratic χ hχ))) t)

/-- The genuine Fourier boundary is exactly the original channel transform, without a mean-integrability premise. -/
theorem boundary {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (σ : ι → ℝ) (hσ : ∀ i, 0 ≤ σ i) (hlim : Tendsto σ l (𝓝 0)) :
    Tendsto (fun i => 𝓕 (damped χ hχ n φ hφ ha hs (σ i) (hσ i))) l
      (𝓝 (channelTransform (χ⁻¹) (FrickeEisensteinContinuation.inverse_nonquadratic χ hχ)
        (OriginalFricke.operator χ (value χ n φ hφ ha hs)))) :=
  HalfLineFourierBoundary.tendsto_fourier _ σ hσ hlim _

end DirichletWeylBound.OriginalDampedFrickeTransform
