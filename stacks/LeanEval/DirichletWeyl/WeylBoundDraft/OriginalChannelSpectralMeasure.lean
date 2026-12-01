module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalChannelProjection
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalLogChannelResolvent

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalChannelSpectralMeasure
open Complex MeasureTheory CompactQuotientL2 EffectiveNebentypus
open NonquadraticLogarithmicChannel OriginalChannelProjection ScalarFourierResolvent
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1)

/-- The actual nonnegative Laplacian spectral parameter of this channel. -/
def spectralValue (t : ℝ) : ℝ := 1/4 + (2*Real.pi*t)^2

lemma spectralValue_nonneg (t : ℝ) : 0 ≤ spectralValue t := by
  unfold spectralValue
  positivity

lemma shifted_spectralValue (t : ℝ) : frequency (5/4) t = 1 + spectralValue t := by
  unfold frequency spectralValue
  ring

/-- Actual original quotient resolvent, followed by the actual restriction and Fourier transform. -/
theorem transform_resolvent_projection (F : DomainL2 q) :
    channelTransform χ hχ
      (AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ) (projection χ hχ F)) =
      multiplier (5/4) (by norm_num) (channelTransform χ hχ F) := by
  rw [projection_apply, OriginalLogChannelResolvent.apply]
  change transform (restriction χ hχ (channel χ hχ
    (resolvent (5/4) (by norm_num) (restriction χ hχ F)))) = _
  rw [restriction_channel, transform_resolvent]
  rfl

/-- Literal a.e. coefficient multiplier, with the original Laplacian's spectral value. -/
theorem transform_resolvent_projection_ae (F : DomainL2 q) :
    (channelTransform χ hχ
      (AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ) (projection χ hχ F)) : ℝ → ℂ)
      =ᵐ[volume] fun t => (((1 + spectralValue t)⁻¹ : ℝ) : ℂ) * channelTransform χ hχ F t := by
  rw [transform_resolvent_projection]
  simpa only [symbol, shifted_spectralValue] using
    multiplier_ae (5/4) (by norm_num) (channelTransform χ hχ F)

lemma inner_resolvent_projection (F G : DomainL2 q) :
    inner ℂ F
      (AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ) (projection χ hχ G)) =
      inner ℂ (channelTransform χ hχ F)
        (multiplier (5/4) (by norm_num) (channelTransform χ hχ G)) := by
  rw [projection_apply, OriginalLogChannelResolvent.apply,
    ← IsometricChannelProjection.inner_restriction (channel χ hχ)]
  exact (transform.inner_map_map _ _).symm.trans (by rw [transform_resolvent]; rfl)

lemma pointwise_inner (F : H) (t : ℝ) :
    inner ℂ (F t) (symbol (5/4) t * F t) =
      ((((1 + spectralValue t)⁻¹ * ‖F t‖^2 : ℝ)) : ℂ) := by
  rw [RCLike.inner_apply, symbol, shifted_spectralValue]
  calc
    _ = (((1 + spectralValue t)⁻¹ : ℝ) : ℂ) * (conj (F t) * F t) := by ring
    _ = _ := by rw [Complex.conj_mul']; push_cast; ring

/-- Integrability is inherited from the two actual L² vectors, not an additional premise. -/
theorem integrable_density (F : DomainL2 q) :
    Integrable (fun t => (1 + spectralValue t)⁻¹ * ‖channelTransform χ hχ F t‖^2) volume := by
  have hi := L2.integrable_inner (𝕜 := ℂ) (channelTransform χ hχ F)
    (multiplier (5/4) (by norm_num) (channelTransform χ hχ F))
  have he : (fun t => inner ℂ (channelTransform χ hχ F t)
      (multiplier (5/4) (by norm_num) (channelTransform χ hχ F) t)) =ᵐ[volume]
      (fun t => (((1 + spectralValue t)⁻¹ * ‖channelTransform χ hχ F t‖^2 : ℝ) : ℂ)) := by
    filter_upwards [multiplier_ae (5/4) (by norm_num) (channelTransform χ hχ F)] with t ht
    rw [ht, pointwise_inner]
  exact (Complex.reCLM.integrable_comp (hi.congr he))

/-- Positive integral formula for the genuine original resolvent on the original channel projection. -/
theorem integral_resolvent_projection (F : DomainL2 q) :
    inner ℂ F
      (AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ) (projection χ hχ F)) =
      (((∫ t : ℝ, (1 + spectralValue t)⁻¹ * ‖channelTransform χ hχ F t‖^2) : ℝ) : ℂ) := by
  rw [inner_resolvent_projection, L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [multiplier_ae (5/4) (by norm_num) (channelTransform χ hχ F)] with t ht
  rw [ht, pointwise_inner]

lemma re_inner_resolvent_nonneg (F : DomainL2 q) :
    0 ≤ (inner ℂ F
      (AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ) (projection χ hχ F))).re := by
  rw [integral_resolvent_projection, Complex.ofReal_re]
  apply integral_nonneg
  intro t
  exact mul_nonneg (inv_nonneg.mpr (by linarith [spectralValue_nonneg t])) (sq_nonneg _)

end DirichletWeylBound.OriginalChannelSpectralMeasure
